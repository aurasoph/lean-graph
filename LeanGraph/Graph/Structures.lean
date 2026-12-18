/-
Copyright (c) 2024 LeanGraph Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanGraph Contributors
-/
module

public import Lean.Environment
public import Lean.CoreM
import Lean.Data.NameMap.Basic
import Lean.Structure
public import LeanGraph.Graph.FilterCommon

open Lean

/-!
# Structure and Typeclass Relationship Graph

Captures two types of relationships:
1. **Extends**: Explicit inheritance (A extends B)
2. **Field**: Semantic composition (A has a field/parameter of type B)
-/

namespace Lean.Environment

/-- Result of structure analysis -/
public structure StructureAnalysis where
  extendsEdges : NameMap (Array Name)
  fieldEdges : NameMap (Array Name)
  allNodes : NameSet
  deriving Inhabited

/--
Get the parent structures of a structure/class by examining its structure info.
-/
private def getParentStructures (env : Environment) (structName : Name) : Array Name := Id.run do
  if let some info := Lean.getStructureInfo? env structName then
    return info.parentInfo.map (·.structName)
  else
    return #[]

/--
Extract structure/class names from an expression.
-/
private def extractStructuresFromExpr (env : Environment) (e : Expr) : NameSet :=
  let rec walk (expr : Expr) (acc : NameSet) : NameSet :=
    match expr with
    | Expr.const n _ =>
      if Lean.getStructureInfo? env n |>.isSome then acc.insert n else acc
    | Expr.app f a =>
      walk a (walk f acc)
    | Expr.forallE _ t b _ =>
      walk b (walk t acc)
    | Expr.lam _ t b _ =>
      walk b (walk t acc)
    | _ => acc
  walk e ∅

private def getFieldDependencies (env : Environment) (structName : Name) : Array Name := Id.run do
  let ctorName := structName.append `mk
  match env.find? ctorName with
  | none => return #[]
  | some info =>
    let fieldStructs := extractStructuresFromExpr env info.type
    let parents := getParentStructures env structName |>.foldl (init := NameSet.empty) (·.insert ·)
    let filtered := (fieldStructs.erase structName)
    let filtered := parents.foldl (init := filtered) (·.erase ·)
    return filtered.toArray

/--
Build the structure/typeclass relationship graph, distinguishing between
inheritance (extends) and composition (fields).
-/
public def analyzeStructures (env : Environment) (includeAll : Bool := false) : CoreM StructureAnalysis := do
  let (extendsEdges, fieldEdges, allNodes) ←
    env.constants.foldM (init := ({}, {}, {})) fun (extendsEdges, fieldEdges, allNodes) name _ => do
      if !shouldIncludeConstant env name includeAll then
        return (extendsEdges, fieldEdges, allNodes)

      if let some _sinfo := Lean.getStructureInfo? env name then
        let mut allNodes := allNodes.insert name
        let mut extendsEdges := extendsEdges
        let mut fieldEdges := fieldEdges

        -- 1. Inheritance edges
        let parents := getParentStructures env name
        let filteredParents ← applyTransitiveClosure env parents includeAll
        if filteredParents.size > 0 then
          extendsEdges := extendsEdges.insert name filteredParents
          for p in filteredParents do allNodes := allNodes.insert p

        -- 2. Field dependencies
        let fields := getFieldDependencies env name
        let filteredFields ← applyTransitiveClosure env fields includeAll
        if filteredFields.size > 0 then
          fieldEdges := fieldEdges.insert name filteredFields
          for f in filteredFields do allNodes := allNodes.insert f

        return (extendsEdges, fieldEdges, allNodes)
      else
        return (extendsEdges, fieldEdges, allNodes)

  return { extendsEdges := extendsEdges, fieldEdges := fieldEdges, allNodes := allNodes }

/-- Compatibility wrapper for the old structuresGraph API -/
public def structuresGraph (env : Environment) (includeAll : Bool := false) : CoreM (NameMap (Array Name)) := do
  let analysis ← analyzeStructures env includeAll
  let mut combined : NameMap (Array Name) := {}

  -- Initialize with all nodes found (including leaf nodes)
  for name in analysis.allNodes.toList do
    combined := combined.insert name #[]

  -- Add extends edges
  for (name, parents) in analysis.extendsEdges.toList do
    combined := combined.insert name parents

  -- Merge field edges
  for (name, fields) in analysis.fieldEdges.toList do
    let existing := combined.find? name |>.getD #[]
    let seen : NameSet := existing.foldl (·.insert ·) {}
    let merged := (fields.foldl (init := (existing, seen)) fun (acc, s) f =>
      if s.contains f then (acc, s) else (acc.push f, s.insert f)).1
    combined := combined.insert name merged

  return combined

end Lean.Environment
