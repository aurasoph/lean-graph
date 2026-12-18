/-
Copyright (c) 2024 LeanGraph Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanGraph Contributors
-/
module

public import Lean.Environment
public import Lean.CoreM
public import LeanGraph.Graph.FilterCommon
import Lean.Data.NameMap.Basic
import Lean.Meta.Match.MatcherInfo

open Lean Meta

/-!
# Proof Dependency Graph (Logic Mode)

Constructs a dependency graph based on proof bodies and definition values.
Unlike type dependencies, this extracts constants from the actual implementations.

For theorems: dependencies from the proof body
For definitions: dependencies from the definition body
-/

namespace Lean.Environment

private def irreducibleDefDeps (env : Environment) (name : Name) (value : Expr) :
    Array Name := Id.run do
  let .str pre s := name | return #[]
  let sibling := .str pre (s ++ "_def")
  let some (.thmInfo lemmaInfo) := env.find? sibling | return #[]
  -- Mathlib emits a primitive projection from an opaque Subtype (Eq definition).
  -- Also accept the equivalent Subtype.val application.
  let some wrapper := (match value.consumeMData with
    | .proj ``Subtype 0 wrapper => some wrapper
    | .app fn wrapper => if fn.getAppFn.isConstOf ``Subtype.val then some wrapper else none
    | _ => none) | return #[]
  let .const wrapperName _ := wrapper.consumeMData | return #[]
  let some (.opaqueInfo wrapperInfo) := env.find? wrapperName | return #[]
  let .app subtype predicate := wrapperInfo.type.consumeMData | return #[]
  unless subtype.getAppFn.isConstOf ``Subtype do return #[]
  let .app eq body := predicate.consumeMData | return #[]
  unless eq.getAppFn.isConstOf ``Eq do return #[]
  let .const bodyName _ := body.consumeMData | return #[]
  let some (.defnInfo bodyInfo) := env.find? bodyName | return #[]
  -- These constants already occur behind the wrapper, so the sibling cannot
  -- introduce a forward dependency that leads back to this definition.
  let wrapperDeps := wrapperInfo.type.getUsedConstantsAsSet
  let bodyDeps := bodyInfo.value.getUsedConstantsAsSet
  return lemmaInfo.type.getUsedConstants.filter fun dep =>
    dep != name && dep != sibling && (wrapperDeps.contains dep || bodyDeps.contains dep)

/--
Raw value dependencies of a constant: the constants used in its body/value, with
no filtering and no expand-through. Theorems and definitions use their value's
`getUsedConstants`; an `irreducible_def` additionally recovers the deps hidden
behind its opaque wrapper via the auto-generated `{name}_def` sibling theorem.
Anything without a value (axioms, inductives, constructors, recursors) yields `#[]`.
-/
public def valueDeps (env : Environment) (name : Name) (info : ConstantInfo) : Array Name :=
  match info with
  | .thmInfo val => val.value.getUsedConstants
  | .defnInfo val =>
    let direct := val.value.getUsedConstants
    let irredDeps := irreducibleDefDeps env name val.value
    if irredDeps.isEmpty then
      direct
    else
      let seen : NameSet := direct.foldl (·.insert ·) {}
      (irredDeps.foldl (init := (direct, seen)) fun (acc, s) d =>
        if s.contains d then (acc, s) else (acc.push d, s.insert d)).1
  | _ => match info.value? with
    | some v => v.getUsedConstants
    | none => #[]

/--
Complete kernel value dependencies of a constant: extends `valueDeps` to also
collect kernel auxiliary dependencies for `.inductInfo` (`ctors` and mutual
siblings in `all`) and `.recInfo` (constants referenced in `rules.rhs`).
-/
public def valueDepsComplete (env : Environment) (name : Name) (info : ConstantInfo) : Array Name :=
  match info with
  | .inductInfo val => Id.run do
    let mut out : Array Name := #[]
    let mut seen : NameSet := {}
    for c in val.ctors do
      if !seen.contains c then
        out := out.push c
        seen := seen.insert c
    for m in val.all do
      if m != name && !seen.contains m then
        out := out.push m
        seen := seen.insert m
    return out
  | .recInfo val => Id.run do
    let mut out : Array Name := #[]
    let mut seen : NameSet := {}
    for rule in val.rules do
      for c in rule.rhs.getUsedConstants do
        if !seen.contains c then
          out := out.push c
          seen := seen.insert c
    return out
  | _ => valueDeps env name info

private def applyTransitiveClosureChunked (env : Environment) (deps : Array Name)
    (includeAll : Bool := false) : CoreM (Array Name) :=
  applyTransitiveClosureForProofDeps env deps includeAll

-- Stream proof-deps graph directly to file handle
public def proofDepsGraphStreaming (env : Environment)
    (handle : IO.FS.Handle)
    (includeAll : Bool := false) : CoreM Unit := do
  let totalCount := env.constants.fold (init := 0) fun n _ _ => n + 1

  IO.eprintln "Starting proof-deps graph generation (streaming)..."

  let (processedCount, skippedCount, edgeCount, isolatedNodes) ←
    env.constants.foldM (init := (0, 0, 0, 0)) fun (processedCount, skippedCount, edgeCount, isolatedNodes) name info => do
      let processedCount := processedCount + 1

      if processedCount % 5000 == 0 then
        IO.eprintln s!"Processing constant {processedCount}/{totalCount}: {name}"

      if !shouldIncludeConstantInProofDeps env name includeAll then
        return (processedCount, skippedCount + 1, edgeCount, isolatedNodes)

      let deps := valueDeps env name info
      let processedDeps ← applyTransitiveClosureForProofDeps env deps includeAll

      if processedDeps.isEmpty then
        handle.putStrLn s!"  \"{name}\";"
        return (processedCount, skippedCount, edgeCount, isolatedNodes + 1)
      else
        let mut edgeCount := edgeCount
        for dep in processedDeps do
          handle.putStrLn s!"  \"{dep}\" -> \"{name}\";"
          edgeCount := edgeCount + 1
        if edgeCount % 1000 == 0 then
          _ ← handle.flush
        return (processedCount, skippedCount, edgeCount, isolatedNodes)

  IO.eprintln s!"Completed: {processedCount} constants iterated, {skippedCount} skipped, {edgeCount} edges, {isolatedNodes} isolated nodes"

/--
Build a proof dependencies graph from the Lean environment.
-/
public def proofDepsGraph (env : Environment) (includeAll : Bool := false) :
    CoreM (NameMap (Array Name)) := do
  IO.eprintln "Starting proof-deps graph generation..."

  let (graph, processedCount, skippedCount) ←
    env.constants.foldM (init := ({}, 0, 0)) fun (graph, processedCount, skippedCount) name info => do
      let processedCount := processedCount + 1

      if processedCount % 5000 == 0 then
        IO.eprintln s!"Processing constant {processedCount}: {name}"

      if !shouldIncludeConstantInProofDeps env name includeAll then
        return (graph, processedCount, skippedCount + 1)

      match info with
      | .thmInfo _ | .defnInfo _ | .axiomInfo _ =>
        let processedDeps ← applyTransitiveClosureForProofDeps env (valueDeps env name info) includeAll
        return (graph.insert name processedDeps, processedCount, skippedCount)
      | _ =>
        return (graph, processedCount, skippedCount)

  IO.eprintln s!"Completed: {processedCount} constants iterated, {skippedCount} skipped"
  return graph

end Lean.Environment
