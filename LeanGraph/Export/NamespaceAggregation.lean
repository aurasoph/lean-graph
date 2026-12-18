/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/
module

public import LeanGraph.Export.ModuleAggregation

open Lean
open LeanGraph.Unified.Aggregation

/-!
# Namespace-Level Graph Aggregation

Groups modules by their depth-2 Lean name prefix (`Mathlib.Algebra`, `Init.Data`, etc.).
Names with fewer than two components are used as-is.
-/

namespace LeanGraph.Unified.NamespaceAggregation

/-- Namespace-level dependency graph aggregated from a `ModuleGraph`. -/
public structure NamespaceGraph where
  /-- Set of depth-2 namespace nodes. -/
  nodes : Std.HashSet Name
  /-- Number of modules in each namespace. -/
  nodeModuleCounts : NameMap Nat
  /-- Total declarations across modules in each namespace. -/
  nodeDeclCounts : NameMap Nat
  /-- Inter-namespace edge weights (`sourceNs ↦ targetNs ↦ weight`). -/
  edges : NameMap (NameMap Nat)
  deriving Inhabited

/-- Extracts up to the first two components of `modName`. -/
private def namespaceOf (modName : Name) : Name :=
  match modName.components with
  | []         => .anonymous
  | [a]        => a
  | a :: b :: _ => a ++ b

private def csvEscape (s : String) : String :=
  ((s.replace "\n" " ").replace "\r" " ").replace "\"" "\"\""

/-- Aggregates `mg` up to depth-2 namespace prefixes. -/
public def buildNamespaceGraph (mg : ModuleGraph) : NamespaceGraph := Id.run do
  let mut modToNs : Std.HashMap Name Name := Std.HashMap.emptyWithCapacity mg.nodes.size
  let mut nsModMap : Std.HashMap Name Nat := {}
  let mut nsDeclMap : Std.HashMap Name Nat := {}

  for modName in mg.nodes do
    let ns := namespaceOf modName
    modToNs := modToNs.insert modName ns
    nsModMap := nsModMap.alter ns fun c? => some (c?.getD 0 + 1)
    let declsInMod := mg.declCounts.find? modName |>.getD 0
    nsDeclMap := nsDeclMap.alter ns fun c? => some (c?.getD 0 + declsInMod)

  let mut nodes : Std.HashSet Name := Std.HashSet.emptyWithCapacity nsModMap.size
  let mut nsModCounts : NameMap Nat := {}
  for (ns, cnt) in nsModMap do
    nodes := nodes.insert ns
    nsModCounts := nsModCounts.insert ns cnt

  let nsDeclCounts : NameMap Nat :=
    nsDeclMap.fold (init := {}) fun acc ns cnt => acc.insert ns cnt

  let mut nsEdgeMap : Std.HashMap Name (Std.HashMap Name Nat) := {}
  for (srcMod, tgtCounts) in mg.edgeCounts do
    let srcNs := modToNs.getD srcMod .anonymous
    if srcNs.isAnonymous then continue
    for (tgtMod, weight) in tgtCounts do
      let tgtNs := modToNs.getD tgtMod .anonymous
      if tgtNs.isAnonymous then continue
      nsEdgeMap := nsEdgeMap.alter srcNs fun
        | some row => some (row.alter tgtNs fun w? => some (w?.getD 0 + weight))
        | none     => some (({} : Std.HashMap Name Nat).insert tgtNs weight)

  let nsEdges : NameMap (NameMap Nat) :=
    nsEdgeMap.fold (init := {}) fun acc srcNs row =>
      acc.insert srcNs (row.fold (init := {}) fun a tgtNs w => a.insert tgtNs w)

  return { nodes, nodeModuleCounts := nsModCounts, nodeDeclCounts := nsDeclCounts, edges := nsEdges }

/-- Writes `ng` to `<basePath>_namespace_nodes.csv` and `<basePath>_namespace_edges.csv`. -/
public def writeNamespaceGraph (ng : NamespaceGraph) (basePath : String) : IO Unit := do
  let nodesPath : System.FilePath := ⟨basePath ++ "_namespace_nodes.csv"⟩
  IO.eprintln s!"[Namespace Aggregation] Writing namespace nodes to {nodesPath}"
  IO.FS.withFile nodesPath .write fun nodesHandle => do
    nodesHandle.putStrLn "namespace,module_count,declaration_count"
    for ns in ng.nodes do
      let mc := ng.nodeModuleCounts.find? ns |>.getD 0
      let dc := ng.nodeDeclCounts.find? ns |>.getD 0
      nodesHandle.putStrLn s!"\"{csvEscape ns.toString}\",{mc},{dc}"
    nodesHandle.flush

  let edgesPath : System.FilePath := ⟨basePath ++ "_namespace_edges.csv"⟩
  IO.eprintln s!"[Namespace Aggregation] Writing namespace edges to {edgesPath}"
  IO.FS.withFile edgesPath .write fun edgesHandle => do
    edgesHandle.putStrLn "source,target,weight"
    for (srcNs, tgtCounts) in ng.edges do
      let srcEsc := csvEscape srcNs.toString
      for (tgtNs, weight) in tgtCounts do
        edgesHandle.putStrLn s!"\"{srcEsc}\",\"{csvEscape tgtNs.toString}\",{weight}"
    edgesHandle.flush

  let totalEdges := ng.edges.foldl (init := 0) fun acc _ m => acc + m.size
  IO.eprintln s!"[Namespace Aggregation] Wrote {ng.nodes.size} namespaces and {totalEdges} edges"

end LeanGraph.Unified.NamespaceAggregation
