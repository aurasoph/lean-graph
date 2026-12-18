/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/
module

public import Lean.Environment
public import LeanGraph.Types
public import LeanGraph.Graph.Origin
import LeanGraph.Lean.Environment

open Lean
open LeanGraph.Types
open LeanGraph.Origin

/-!
# Core Graph Queries

Pure, reusable queries over `Environment`, `UnifiedGraph`, and `DeclOrigin`:

- `commandSiblings` / `commandSiblingsFromEnv`: group declarations sharing an
  enclosing source command (e.g. `@[to_additive]` twins, nested `where` helpers,
  inductives + constructors/recursors)
- `affectedModules`: reverse import closure in topological import order
- `buildReverseIndex`: invert a `UnifiedGraph` into reverse dependency lists
- `bfs`: depth-bounded breadth-first search returning `(Name × Nat × Option Name)`
  with shallowest-parent attribution
- `bfsTagged`: two-edge-kind BFS (e.g. reverse uses + command siblings) that
  reports the discovering edge kind without concatenating neighbor arrays
- `resolveUserName` / `buildPrivateNameIndex` / `resolveUserNameWith`:
  private-aware name lookup handling `privateToUserName`
-/

namespace LeanGraph.Query

/-- Extract signature dependency target names for `name` from a `UnifiedGraph`. -/
public def sigDepsOf (g : UnifiedGraph) (name : Name) : Array Name :=
  ((g.signatureEdges.find? name).getD #[]).map Prod.fst

/-- Extract value (proof + def) dependency target names for `name` from a `UnifiedGraph`. -/
public def valueDepsOf (g : UnifiedGraph) (name : Name) : Array Name :=
  (g.proofEdges.find? name).getD #[] ++ (g.defEdges.find? name).getD #[]

private def groupModuleRanges (byModule : Std.HashMap Name (Array (Name × DeclRange))) :
    Std.HashMap Name (Array Name) := Id.run do
  let le (a b : UInt32 × UInt32) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  let lt (a b : UInt32 × UInt32) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let mut result : Std.HashMap Name (Array Name) := {}
  for (_, rows) in byModule do
    -- Start ascending, end descending: an enclosing command sorts before its members.
    -- `Array.qsort` requires a strict weak ordering (`<`, never `≤`).
    let sorted := rows.qsort fun (_, r1) (_, r2) =>
      let s1 := (r1.startLine, r1.startCol)
      let s2 := (r2.startLine, r2.startCol)
      if s1 != s2 then lt s1 s2
      else lt (r2.endLine, r2.endCol) (r1.endLine, r1.endCol)
    let mut groups : Array (Array Name) := #[]
    let mut curStart : UInt32 × UInt32 := (0, 0)
    let mut curStop  : UInt32 × UInt32 := (0, 0)
    for (name, r) in sorted do
      let start := (r.startLine, r.startCol)
      let stop  := (r.endLine, r.endCol)
      if !groups.isEmpty &&
          ((!le curStop start && le stop curStop) || (start == curStart && stop == curStop)) then
        groups := groups.modify (groups.size - 1) (·.push name)
      else
        groups := groups.push #[name]
        curStart := start
        curStop  := stop
    for group in groups do
      if group.size > 1 then
        for name in group do
          result := result.insert name group
  return result

/--
Group declarations that come from the same source command using `DeclOrigin` ranges,
keyed by each member of every multi-declaration command group.
-/
public def commandSiblings (env : Environment) (origins : Std.HashMap Name DeclOrigin)
    (names : Array Name) : Std.HashMap Name (Array Name) := Id.run do
  let mut byModule : Std.HashMap Name (Array (Name × DeclRange)) := {}
  for name in names do
    let some origin := origins[name]? | continue
    let some range := origin.range? | continue
    let some mod := env.moduleOf? name | continue
    byModule := byModule.alter mod fun
      | some rows => some (rows.push (name, range))
      | none      => some #[(name, range)]
  return groupModuleRanges byModule

/--
Group declarations from the same source command directly from `declRangeExt`
without precomputing `DeclOrigin` records.
-/
public def commandSiblingsFromEnv (env : Environment) (names : Array Name) :
    Std.HashMap Name (Array Name) := Id.run do
  let mut byModule : Std.HashMap Name (Array (Name × DeclRange)) := {}
  for name in names do
    let r? :=
      if isKernelAuxDecl env name then
        findDeclRangesCore? env name.getPrefix <|> findDeclRangesCore? env name
      else
        findDeclRangesCore? env name
    let some r := r? | continue
    let some mod := env.moduleOf? name | continue
    let range := DeclRange.ofRanges r
    byModule := byModule.alter mod fun
      | some rows => some (rows.push (name, range))
      | none      => some #[(name, range)]
  return groupModuleRanges byModule

/--
Compute the reverse import closure of `seedModules` in topological import order
(`env.header.moduleNames`, plus `env.header.mainModule` when non-anonymous).
A module is included if it is in `seedModules` or transitively imports one of them,
filtered by `inScope`.
-/
public def affectedModules (env : Environment) (seedModules : Array Name)
    (inScope : Name → Bool := fun _ => true) : Array Name := Id.run do
  let mut affected : Std.HashSet Name :=
    seedModules.foldl (init := Std.HashSet.emptyWithCapacity seedModules.size) (·.insert ·)
  let mut result : Array Name := #[]
  for h : i in 0...env.header.moduleNames.size do
    let mod := env.header.moduleNames[i]
    let importsAffected := match env.header.moduleData[i]? with
      | some data => data.imports.any fun imp => affected.contains imp.module
      | none      => false
    if affected.contains mod || importsAffected then
      affected := affected.insert mod
      if inScope mod then
        result := result.push mod
  let mainMod := env.header.mainModule
  if !mainMod.isAnonymous && !env.header.moduleNames.contains mainMod then
    if affected.contains mainMod ||
        env.header.imports.any (fun imp => affected.contains imp.module) then
      if inScope mainMod then
        result := result.push mainMod
  return result

/--
Build a reverse dependency index mapping each target `dep` to all source declarations
in `g` that depend on `dep` (via signature, proof, or definition edges, and optionally
semantic overlays when `includeOverlays := true`). Each source appears at most once
per dependency.
-/
public def buildReverseIndex (g : UnifiedGraph) (includeOverlays : Bool := false) :
    Std.HashMap Name (Array Name) := Id.run do
  let mut rev : Std.HashMap Name (Array Name) := {}
  let addEdge (rev : Std.HashMap Name (Array Name)) (src dep : Name) :
      Std.HashMap Name (Array Name) :=
    -- `alter` keeps both the map and inner array at refcount 1 (true O(1) push) and
    -- deduplicates per-source in O(1) since all edges of `src` are processed together.
    rev.alter dep fun
      | some cur => some (if cur.back? == some src then cur else cur.push src)
      | none     => some #[src]
  for src in g.nodes do
    if let some sigs := g.signatureEdges.find? src then
      for (dep, _) in sigs do
        rev := addEdge rev src dep
    if let some proofs := g.proofEdges.find? src then
      for dep in proofs do
        rev := addEdge rev src dep
    if let some defs := g.defEdges.find? src then
      for dep in defs do
        rev := addEdge rev src dep
    if includeOverlays then
      if let some exts := g.extendsEdges.find? src then
        for dep in exts do
          rev := addEdge rev src dep
      if let some flds := g.fieldEdges.find? src then
        for dep in flds do
          rev := addEdge rev src dep
      if let some docs := g.docRefEdges.find? src then
        for dep in docs do
          rev := addEdge rev src dep
  return rev

/--
Depth-bounded breadth-first search starting from `seeds` along `next`.

Returns visited nodes in BFS discovery order as `(name, depth, parent?)`:
- Every seed gets `(seed, 0, none)`.
- Every discovered node `v` gets `(v, depth, some u)` where `u` is the first
  node at `depth - 1` that expanded to `v`.
- When `maxDepth? = some d`, nodes at depth `d` are included in the result
  but are not expanded further.
-/
public def bfs (seeds : Array Name) (next : Name → Array Name)
    (maxDepth? : Option Nat := none) : Array (Name × Nat × Option Name) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut result : Array (Name × Nat × Option Name) := #[]
  let mut frontier : Array Name := #[]
  for s in seeds do
    if !seen.contains s then
      seen := seen.insert s
      result := result.push (s, 0, none)
      frontier := frontier.push s
  let mut depth : Nat := 0
  while !frontier.isEmpty do
    if maxDepth? == some depth then break
    let nextDepth := depth + 1
    let mut nextFrontier : Array Name := #[]
    for u in frontier do
      for v in next u do
        if !seen.contains v then
          seen := seen.insert v
          result := result.push (v, nextDepth, some u)
          nextFrontier := nextFrontier.push v
    frontier := nextFrontier
    depth := nextDepth
  return result

/--
Depth-bounded breadth-first search from `seeds` along two edge functions,
tagging each discovery with the edge kind that produced it.

Behaves like `bfs seeds (fun u => primary u ++ secondary u) maxDepth?` but never
allocates the concatenated neighbor array, and reports the edge kind directly.

Returns visited nodes in BFS discovery order as `(name, depth, parentInfo?)`:
- Every (deduplicated) seed gets `(seed, 0, none)`.
- A node `v` first discovered through `primary u` gets `(v, depth, some (u, false))`.
- A node `v` first discovered through `secondary u` gets `(v, depth, some (u, true))`.
- For each frontier node `u`, `primary u` is fully expanded before `secondary u`,
  so when `v` is reachable from `u` by both kinds, the primary edge wins.
- When `maxDepth? = some d`, nodes at depth `d` are included in the result
  but are not expanded further.
-/
public def bfsTagged (seeds : Array Name)
    (primary : Name → Array Name) (secondary : Name → Array Name)
    (maxDepth? : Option Nat := none) : Array (Name × Nat × Option (Name × Bool)) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut result : Array (Name × Nat × Option (Name × Bool)) := #[]
  let mut frontier : Array Name := #[]
  for s in seeds do
    if !seen.contains s then
      seen := seen.insert s
      result := result.push (s, 0, none)
      frontier := frontier.push s
  let mut depth : Nat := 0
  while !frontier.isEmpty do
    if maxDepth? == some depth then break
    let nextDepth := depth + 1
    let mut nextFrontier : Array Name := #[]
    for u in frontier do
      for v in primary u do
        if !seen.contains v then
          seen := seen.insert v
          result := result.push (v, nextDepth, some (u, false))
          nextFrontier := nextFrontier.push v
      for v in secondary u do
        if !seen.contains v then
          seen := seen.insert v
          result := result.push (v, nextDepth, some (u, true))
          nextFrontier := nextFrontier.push v
    frontier := nextFrontier
    depth := nextDepth
  return result

/--
Build a lookup index mapping `privateToUserName n` to all private declarations
`n` in `env`. Use with `resolveUserNameWith` for O(1) batch resolution.
-/
public def buildPrivateNameIndex (env : Environment) : Std.HashMap Name (Array Name) :=
  env.constants.fold (init := {}) fun acc name _ =>
    if isPrivateName name then
      let user := privateToUserName name
      acc.alter user fun
        | some xs => some (xs.push name)
        | none    => some #[name]
    else
      acc

/--
Resolve a user-facing `Name` against `env` using a prebuilt `privateIndex`,
handling `private` declarations whose environment names carry `_private.<Mod>.0.`.

Resolution order:
1. Exact match in `env` (`env.contains name`).
2. If `module? = some mod`, check `mkPrivateNameCore mod name` directly.
3. Fall back to `privateIndex[name]?`, preferring a candidate in `module?` if given.
-/
public def resolveUserNameWith (env : Environment)
    (privateIndex : Std.HashMap Name (Array Name))
    (name : Name) (module? : Option Name := none) : Option Name :=
  if env.contains name then
    some name
  else
    let direct? : Option Name := module?.bind fun mod =>
      let cand := mkPrivateNameCore mod name
      if env.contains cand then some cand else none
    match direct? with
    | some n => some n
    | none =>
      match privateIndex[name]? with
      | none => none
      | some cands =>
        match module? with
        | some mod =>
          cands.find? (fun n => env.moduleOf? n == some mod) <|> cands[0]?
        | none => cands[0]?

/--
Resolve a user-facing `Name` against `env`, handling `private` declarations
whose environment names carry `_private.<Mod>.0.`.

For repeated lookups, prebuild `buildPrivateNameIndex` and call `resolveUserNameWith`.
-/
public def resolveUserName (env : Environment) (name : Name)
    (module? : Option Name := none) : Option Name :=
  if env.contains name then
    some name
  else
    let direct? : Option Name := module?.bind fun mod =>
      let cand := mkPrivateNameCore mod name
      if env.contains cand then some cand else none
    match direct? with
    | some n => some n
    | none =>
      let (exact?, fallback?) := env.constants.fold (init := (none, none)) fun (ex, fb) n _ =>
        if ex.isSome then (ex, fb)
        else if isPrivateName n && privateToUserName n == name then
          match module? with
          | some mod =>
            if env.moduleOf? n == some mod then (some n, fb)
            else (ex, fb <|> some n)
          | none => (some n, fb)
        else (ex, fb)
      exact? <|> fallback?

end LeanGraph.Query
