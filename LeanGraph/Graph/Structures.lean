/-
Copyright (c) 2024 LeanGraph Contributors. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanGraph Contributors
-/
module

public import Lean.Environment
public import Lean.CoreM
import Lean.Structure
import LeanGraph.Graph.FilterCommon

open Lean

/-!
# Structure and Typeclass Relationship Graph

Captures two types of relationships:
1. **Extends**: Explicit inheritance (`A extends B`)
2. **Field**: Semantic composition (`A` has a field or parameter of type `B`)
-/

namespace Lean.Environment

/-- Result of structure/typeclass inheritance and field composition analysis. -/
public structure StructureAnalysis where
  /-- Direct inheritance edges (`struct ↦ parent structs`). -/
  extendsEdges : NameMap (Array Name)
  /-- Field composition edges (`struct ↦ referenced non-parent structs`). -/
  fieldEdges : NameMap (Array Name)
  /-- Set of all structure nodes appearing in either edge map. -/
  allNodes : NameSet
  deriving Inhabited

/-- Returns the direct parent structures of `structName`, or `#[]` if it is not a structure. -/
private def getParentStructures (env : Environment) (structName : Name) : Array Name :=
  match Lean.getStructureInfo? env structName with
  | some info => info.parentInfo.map (·.structName)
  | none      => #[]

/--
Extracts all structure/class names referenced in `structName`'s constructor type,
excluding `structName` itself and its direct parents.
Uses `Lean.getStructureCtor` so custom constructor names are supported, and
`Expr.getUsedConstants` for DAG-memoized traversal of all expression forms.
-/
private def getFieldDependencies (env : Environment) (structName : Name) : Array Name := Id.run do
  let some ctorName := (Lean.getStructureInfo? env structName).map fun _ =>
    (Lean.getStructureCtor env structName).name | return #[]
  let some info := env.find? ctorName | return #[]
  let parents : Std.HashSet Name :=
    (getParentStructures env structName).foldl (init := {}) (·.insert ·)
  let mut out : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  for n in info.type.getUsedConstants do
    if n != structName && !parents.contains n && (Lean.getStructureInfo? env n).isSome then
      let (has, seen') := seen.containsThenInsert n
      seen := seen'
      if !has then
        out := out.push n
  return out

/--
Builds the structure/typeclass relationship graph, distinguishing between
inheritance (`extendsEdges`) and composition (`fieldEdges`).
-/
public def analyzeStructures (env : Environment) (includeAll : Bool := false) :
    CoreM StructureAnalysis := do
  let (extendsEdges, fieldEdges, allNodes) ←
    env.constants.foldM (init := ({}, {}, {})) fun (extendsEdges, fieldEdges, allNodes) name _ => do
      if !shouldIncludeConstant env name includeAll then
        return (extendsEdges, fieldEdges, allNodes)

      if (Lean.getStructureInfo? env name).isSome then
        let mut allNodes := allNodes.insert name
        let mut extendsEdges := extendsEdges
        let mut fieldEdges := fieldEdges

        let parents := getParentStructures env name
        let filteredParents ← applyTransitiveClosure env parents includeAll
        if !filteredParents.isEmpty then
          extendsEdges := extendsEdges.insert name filteredParents
          for p in filteredParents do allNodes := allNodes.insert p

        let fields := getFieldDependencies env name
        let filteredFields ← applyTransitiveClosure env fields includeAll
        if !filteredFields.isEmpty then
          fieldEdges := fieldEdges.insert name filteredFields
          for f in filteredFields do allNodes := allNodes.insert f

        return (extendsEdges, fieldEdges, allNodes)
      else
        return (extendsEdges, fieldEdges, allNodes)

  return { extendsEdges, fieldEdges, allNodes }

/-- Compatibility wrapper returning the combined extends + field dependency map. -/
public def structuresGraph (env : Environment) (includeAll : Bool := false) :
    CoreM (NameMap (Array Name)) := do
  let analysis ← analyzeStructures env includeAll
  let mut combined : NameMap (Array Name) :=
    analysis.allNodes.foldl (init := {}) fun acc name => acc.insert name #[]

  combined := analysis.extendsEdges.foldl (init := combined) fun acc name parents =>
    acc.insert name parents

  combined := analysis.fieldEdges.foldl (init := combined) fun acc name fields =>
    let existing := acc.find? name |>.getD #[]
    let seen : Std.HashSet Name :=
      existing.foldl (init := Std.HashSet.emptyWithCapacity existing.size) (·.insert ·)
    let (merged, _) := fields.foldl (init := (existing, seen)) fun (arr, s) f =>
      let (has, s') := s.containsThenInsert f
      if has then (arr, s') else (arr.push f, s')
    acc.insert name merged

  return combined

end Lean.Environment
