/-
Copyright (c) 2024 LeanGraph Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanGraph Contributors
-/
module

public import Lean.Environment
public import Lean.CoreM
import Lean.ProjFns
import Lean.Structure
import LeanGraph.Graph.Origin

open Lean

/-!
# Common Filtering Logic for Dependency Graphs

Shared filtering utilities used across all graph modes.

**Design goal**: a dependency edge means "mathematical knowledge required to understand
or verify this declaration" — not "Lean kernel object referenced by this proof term."

Four filter categories:
1. **Compiler artifacts** — equation lemmas, match blocks, declarations without a distinct
   source position. Identified by `isExplicitAPI`.
2. **Structural plumbing** — auto-generated `A.toB` coercions from `extends`, explicitly
   named class hierarchy coercions, and all class projection functions (field accessors
   like `Mul.mul`, `Norm.norm`). Bodies are pure field accesses with no mathematical content.
3. **Typeclass instances** — kept (both named and anonymous), and tagged with
   `is_instance: true` on each node. Downstream consumers can filter on that
   flag instead of having them silently dropped here.
4. **Tactic internals** — omega/grind/ring/aesop infrastructure. Filtered principally:
   no mathematical content to surface underneath these names.

Pass `includeAll := true` to bypass all filtering (debug / exhaustive mode).
-/

namespace Lean.Environment

/-
Declaration-range lookup and the internal/aux/matcher blacklist are shared with
`LeanGraph.Origin` (`findDeclRangesCore?`, `isBlackListedDecl`) so every filter
in LeanGraph agrees on which declarations are compiler-generated.
-/

/--
Determine if a declaration represents part of the "Explicit API" (written by a human).
Identifies compiler-generated "ghost" declarations by checking source position.
-/
public def isExplicitAPI (env : Environment) (name : Name) : Bool :=
  match LeanGraph.Origin.findDeclRangesCore? env name with
  | none => false
  | some ranges =>
    match name.getPrefix with
    | .anonymous => true
    | prefixName =>
      match LeanGraph.Origin.findDeclRangesCore? env prefixName with
      | none => true
      | some parentRanges =>
        ranges.selectionRange.pos != parentRanges.selectionRange.pos

private def isTransitiveStructureAncestor
    (env : Environment) (structName : Name) (targetName : Name) : Bool := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[structName]
  while !stack.isEmpty do
    let some cur := stack.back? | break
    stack := stack.pop
    let (seen, visited') := visited.containsThenInsert cur
    visited := visited'
    if seen then continue
    if let some info := getStructureInfo? env cur then
      for p in info.parentInfo do
        if p.structName == targetName then
          return true
        if !visited.contains p.structName then
          stack := stack.push p.structName
  return false

private def isClassDeclaration (env : Environment) (structName : Name) : Bool :=
  match getStructureInfo? env structName with
  | none => false
  | some info =>
    (info.parentInfo.any fun p =>
      (env.getProjectionFnInfo? p.projFn).any (·.fromClass))
    ||
    (info.fieldInfo.any fun f =>
      (env.getProjectionFnInfo? f.projFn).any (·.fromClass))

/-- Determine if a name is an auto-generated or manually-written structural parent accessor. -/
private def isStructureParentAccessor (env : Environment) (name : Name) : Bool :=
  match getStructureInfo? env name.getPrefix with
  | none => false
  | some sinfo =>
    if sinfo.parentInfo.any (fun p => p.projFn == name) then
      true
    else
      match name with
      | .str _ lastComp =>
        if lastComp.startsWith "to" && lastComp.length > 2 then
          let stripped := (lastComp.drop 2).toString
          if stripped.startsWith "OfNat" && stripped.any Char.isDigit then
            true
          else if isClassDeclaration env name.getPrefix then
            true
          else
            let targetName := Name.str Name.anonymous stripped
            match getStructureInfo? env targetName with
            | none => false
            | some _ => isTransitiveStructureAncestor env name.getPrefix targetName
        else
          false
      | _ => false

/--
Get the "parent" declaration for a compiler-generated declaration.
Used to surface the meaningful parent when expanding through filtered nodes.

The non-ctor / non-rec fallback only returns `name.getPrefix` when the prefix
shares a source-selection position with `name` — meaning the two came from the
same human-written declaration (e.g., `Foo._proof_3` shares its position with
`Foo`). When the source positions differ (or are absent), returns `name`
itself, which signals to the caller to skip the parent edge entirely. This
prevents phantom edges produced by stripping `.X` off a filtered structure
name when the resulting prefix happens to be an unrelated constant.
-/
public def getParentDeclaration (env : Environment) (name : Name) : Name :=
  if let some info := env.find? name then
    match info with
    | .ctorInfo val => val.induct
    | .recInfo val => val.name.getPrefix
    | _ =>
      let parent := name.getPrefix
      match LeanGraph.Origin.findDeclRangesCore? env name,
            LeanGraph.Origin.findDeclRangesCore? env parent with
      | some r1, some r2 =>
        if r1.selectionRange.pos == r2.selectionRange.pos then parent else name
      | _, _ => name
  else
    name

/-- Detect if a name follows the anonymous-instance naming convention (`inst*` or `.inst*`).
Used as a fast pre-filter; named instances are caught by `isInstanceCore`. -/
public def isLikelyInstance (name : Name) : Bool :=
  hasInstComponent (privateToUserName name)
where
  hasInstComponent : Name → Bool
    | .anonymous => false
    | .num pre _ => hasInstComponent pre
    | .str pre s => s.startsWith "inst" || hasInstComponent pre

/--
Whether a declaration should appear as a node in the dependency graph.

Pass `includeAll := true` to skip all filtering (exhaustive/debug mode).

Applies `privateToUserName` before `isInternalDetail` so non-`public`
user declarations in Lean 4 `module` files are not silently dropped.

Tactic infrastructure (elaborators, macros, parsers, etc.) is *not* filtered
here. It is tagged via `nodeTacticObjects` (`is_tactic_object` in NDJSON) so
downstream consumers can filter by tag if desired. See `LeanGraph.Origin` and
`LeanGraph.Graph.Unified` for the structural predicate.
-/
public def shouldIncludeConstant (env : Environment) (name : Name)
    (includeAll : Bool := false) : Bool :=
  if includeAll then true
  else
    -- Shared blacklist: private-aware `isInternalDetail`, aux recursors,
    -- `noConfusion`, recursors, and matchers.
    !LeanGraph.Origin.isBlackListedDecl env name &&
    isExplicitAPI env name &&
    !isStructureParentAccessor env name &&
    !isProjectionFn env name
    -- Anonymous instances (matched by `isLikelyInstance`) are kept; they're
    -- flagged with `is_instance: true` in the node output.
    -- Tactic infrastructure is kept; tagged with `is_tactic_object: true`.

/-- Like `shouldIncludeConstant` but additionally excludes inductive types,
opaque defs, and quotient types from proof dependency graphs (they contribute
no proof-term content). -/
public def shouldIncludeConstantInProofDeps (env : Environment) (name : Name)
    (includeAll : Bool := false) : Bool :=
  shouldIncludeConstant env name includeAll &&
  match env.find? name with
  | some (.inductInfo _) | some (.opaqueInfo _) | some (.quotInfo _) => false
  | _ => true

/--
Apply filtering to a dependency list, expanding through excluded nodes to
recover their mathematical content.

When a dependency is excluded (e.g. a compiler-generated match block), we DFS
into its body to find the real declarations inside.

Expansion is gated: we do NOT expand through projection functions, structural
parent accessors, or typeclass instances — these contain no mathematical
content worth surfacing.
-/
public def applyFiltering (env : Environment) (deps : Array Name)
    (includeAll : Bool := false) (isProof : Bool := false) : CoreM (Array Name) := do
  let shouldInclude (n : Name) : Bool :=
    if isProof then shouldIncludeConstantInProofDeps env n includeAll
    else shouldIncludeConstant env n includeAll

  let mut result : Array Name := #[]
  let mut resultSeen : Std.HashSet Name := {}
  let mut dfsSeen : Std.HashSet Name := {}

  for startDep in deps do
    let mut stack : Array Name := #[startDep]

    while !stack.isEmpty do
      let some dep := stack.back? | break
      stack := stack.pop

      let (seen, dfsSeen') := dfsSeen.containsThenInsert dep
      dfsSeen := dfsSeen'
      if seen then continue

      if shouldInclude dep then
        let (has, resultSeen') := resultSeen.containsThenInsert dep
        resultSeen := resultSeen'
        if !has then
          result := result.push dep
      else
        let parent := getParentDeclaration env dep
        if parent != dep && env.contains parent && shouldInclude parent then
          let (has, resultSeen') := resultSeen.containsThenInsert parent
          resultSeen := resultSeen'
          if !has then
            result := result.push parent

        if isProof &&
           !isProjectionFn env dep &&
           !isStructureParentAccessor env dep &&
           !isLikelyInstance dep then
          if let some info := env.find? dep then
            let subDeps := match info with
              | .thmInfo val  => val.value.getUsedConstants
              | .defnInfo val => val.value.getUsedConstants
              | _ => #[]
            for subDep in subDeps do
              if !dfsSeen.contains subDep then
                stack := stack.push subDep

  return result

/-- Filters `deps` with parent redirection (non-proof mode). Shorthand for `applyFiltering`. -/
public def applyTransitiveClosure (env : Environment) (deps : Array Name)
    (includeAll : Bool := false) : CoreM (Array Name) :=
  applyFiltering env deps includeAll false

/-- Filters `deps` with expand-through closure for proof/value bodies. Shorthand for `applyFiltering`. -/
public def applyTransitiveClosureForProofDeps (env : Environment) (deps : Array Name)
    (includeAll : Bool := false) : CoreM (Array Name) :=
  applyFiltering env deps includeAll true

end Lean.Environment
