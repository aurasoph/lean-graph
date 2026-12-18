/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/
module

public import LeanGraph.Types
import Lean.Data.NameMap.Basic

open Lean
open LeanGraph.Types

/-!
# Module-Level Graph Aggregation

Aggregates declaration-level dependencies in a `UnifiedGraph` up to the module
(file) level, computing inter-module edge weights, module cohesion (fraction of
intra-module edges), and median import utilization (fraction of a target module's
declarations referenced by the importing module).
-/

namespace LeanGraph.Unified.Aggregation

/-- Module-level dependency graph aggregated from a `UnifiedGraph`. -/
public structure ModuleGraph where
  /-- Set of all modules present in the graph. -/
  nodes : Std.HashSet Name
  /-- Inter-module dependency edges (`srcMod ↦ {tgtMod}`). -/
  edges : NameMap (Std.HashSet Name)
  /-- Number of declaration-level edges between each pair of modules (`srcMod ↦ tgtMod ↦ count`). -/
  edgeCounts : NameMap (NameMap Nat)
  /-- Total outgoing declaration-level edges per module (including intra-module edges). -/
  totalOutEdges : NameMap Nat
  /-- Intra-module declaration-level edges per module. -/
  intraEdges : NameMap Nat
  /-- Number of declarations per module. -/
  declCounts : NameMap Nat
  /-- Target declarations referenced by each importing module (`srcMod ↦ tgtMod ↦ {tgtDecl}`). -/
  utilization : NameMap (NameMap (Std.HashSet Name))
  deriving Inhabited

/-- Builds a `ModuleGraph` by folding directly over all six edge layers of `g`. -/
public def buildModuleGraph (g : UnifiedGraph) : ModuleGraph := Id.run do
  let mut nodes : Std.HashSet Name := {}
  let mut declCountsMap : Std.HashMap Name Nat := {}
  for (_, modName) in g.nodeModules do
    nodes := nodes.insert modName
    declCountsMap := declCountsMap.alter modName fun c? => some (c?.getD 0 + 1)

  let mut edgesMap : Std.HashMap Name (Std.HashSet Name) := {}
  let mut countsMap : Std.HashMap Name (Std.HashMap Name Nat) := {}
  let mut totalMap : Std.HashMap Name Nat := {}
  let mut intraMap : Std.HashMap Name Nat := {}
  let mut utilMap : Std.HashMap Name (Std.HashMap Name (Std.HashSet Name)) := {}

  let recordEdge := fun (srcDecl tgtDecl : Name)
      (edgesMap : Std.HashMap Name (Std.HashSet Name))
      (countsMap : Std.HashMap Name (Std.HashMap Name Nat))
      (totalMap : Std.HashMap Name Nat)
      (intraMap : Std.HashMap Name Nat)
      (utilMap : Std.HashMap Name (Std.HashMap Name (Std.HashSet Name))) =>
    let srcMod := g.nodeModules.find? srcDecl |>.getD .anonymous
    let tgtMod := g.nodeModules.find? tgtDecl |>.getD .anonymous
    if srcMod.isAnonymous || tgtMod.isAnonymous then
      (edgesMap, countsMap, totalMap, intraMap, utilMap)
    else
      let totalMap := totalMap.alter srcMod fun c? => some (c?.getD 0 + 1)
      if srcMod == tgtMod then
        let intraMap := intraMap.alter srcMod fun c? => some (c?.getD 0 + 1)
        (edgesMap, countsMap, totalMap, intraMap, utilMap)
      else
        let edgesMap := edgesMap.alter srcMod fun
          | some s => some (s.insert tgtMod)
          | none   => some (({} : Std.HashSet Name).insert tgtMod)
        let countsMap := countsMap.alter srcMod fun
          | some m => some (m.alter tgtMod fun c? => some (c?.getD 0 + 1))
          | none   => some (({} : Std.HashMap Name Nat).insert tgtMod 1)
        -- Track distinct `tgtDecl`s of `tgtMod` referenced by `srcMod`, so utilization
        -- `|referenced tgtDecls| / |declCounts[tgtMod]|` lies in `[0, 1]`.
        let utilMap := utilMap.alter srcMod fun
          | some m =>
            some (m.alter tgtMod fun
              | some s => some (s.insert tgtDecl)
              | none   => some (({} : Std.HashSet Name).insert tgtDecl))
          | none =>
            let s : Std.HashSet Name := ({} : Std.HashSet Name).insert tgtDecl
            some (({} : Std.HashMap Name (Std.HashSet Name)).insert tgtMod s)
        (edgesMap, countsMap, totalMap, intraMap, utilMap)

  for layer in #[g.extendsEdges, g.fieldEdges, g.proofEdges, g.defEdges, g.docRefEdges] do
    for (srcDecl, targets) in layer do
      for tgtDecl in targets do
        (edgesMap, countsMap, totalMap, intraMap, utilMap) :=
          recordEdge srcDecl tgtDecl edgesMap countsMap totalMap intraMap utilMap

  for (srcDecl, targets) in g.signatureEdges do
    for (tgtDecl, _) in targets do
      (edgesMap, countsMap, totalMap, intraMap, utilMap) :=
        recordEdge srcDecl tgtDecl edgesMap countsMap totalMap intraMap utilMap

  let declCounts : NameMap Nat :=
    declCountsMap.fold (init := {}) fun acc k v => acc.insert k v
  let edges : NameMap (Std.HashSet Name) :=
    edgesMap.fold (init := {}) fun acc k v => acc.insert k v
  let edgeCounts : NameMap (NameMap Nat) :=
    countsMap.fold (init := {}) fun acc k inner =>
      acc.insert k (inner.fold (init := {}) fun a tk tv => a.insert tk tv)
  let totalOutEdges : NameMap Nat :=
    totalMap.fold (init := {}) fun acc k v => acc.insert k v
  let intraEdges : NameMap Nat :=
    intraMap.fold (init := {}) fun acc k v => acc.insert k v
  let utilization : NameMap (NameMap (Std.HashSet Name)) :=
    utilMap.fold (init := {}) fun acc k inner =>
      acc.insert k (inner.fold (init := {}) fun a tk tv => a.insert tk tv)

  return { nodes, edges, edgeCounts, totalOutEdges, intraEdges, declCounts, utilization }

/-- Computes the median of `xs` (returns `0.0` when empty). -/
private def median (xs : Array Float) : Float :=
  let sorted := xs.qsort (· < ·)
  let n := sorted.size
  if h : n > 0 then
    if n % 2 == 1 then
      have hMid : n / 2 < sorted.size := Nat.div_lt_self h (by decide)
      sorted[n / 2]
    else
      have hMid : n / 2 < sorted.size := Nat.div_lt_self h (by decide)
      have hPrev : n / 2 - 1 < sorted.size := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hMid
      (sorted[n / 2 - 1] + sorted[n / 2]) / 2.0
  else
    0.0

/-- Returns the intra-module edge fraction for `modName` (`0.0` if it has no outgoing edges). -/
public def moduleCohesion (mg : ModuleGraph) (modName : Name) : Float :=
  let total := mg.totalOutEdges.find? modName |>.getD 0
  if total == 0 then 0.0
  else
    let intra := mg.intraEdges.find? modName |>.getD 0
    Float.ofNat intra / Float.ofNat total

/--
Returns the median import utilization of `modName`: across all modules `tgtMod`
that `modName` references, the median of `|referenced decls in tgtMod| / |decls in tgtMod|`.
-/
public def moduleImportUtilizationMedian (mg : ModuleGraph) (modName : Name) : Float :=
  let srcUtil := mg.utilization.find? modName |>.getD {}
  let ratios : Array Float := srcUtil.foldl (init := #[]) fun acc tgtMod tgtDecls =>
    let tgtTotal := mg.declCounts.find? tgtMod |>.getD 0
    if tgtTotal == 0 then acc
    else acc.push (Float.ofNat tgtDecls.size / Float.ofNat tgtTotal)
  median ratios

private def stripCsvExt (fp : System.FilePath) : String :=
  let s := fp.toString
  if s.endsWith ".csv" then (s.dropEnd 4).toString else s

private def csvEscape (s : String) : String :=
  ((s.replace "\n" " ").replace "\r" " ").replace "\"" "\"\""

private def dotEscape (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\"" "\\\""

/-- Writes `mg` to `<base>_nodes.csv` and `<base>_edges.csv`. -/
public def writeModuleGraphToCSV (mg : ModuleGraph) (filePath : System.FilePath) : IO Unit := do
  IO.eprintln s!"[Module Aggregation] Writing module graph to {filePath}"

  let base := stripCsvExt filePath
  let nodesPath : System.FilePath := ⟨base ++ "_nodes.csv"⟩
  let edgesPath : System.FilePath := ⟨base ++ "_edges.csv"⟩

  IO.FS.withFile nodesPath .write fun nodesHandle => do
    nodesHandle.putStrLn "module,cohesion,import_utilization_median"
    for modName in mg.nodes do
      let cohesion := moduleCohesion mg modName
      let utilMed := moduleImportUtilizationMedian mg modName
      nodesHandle.putStrLn s!"\"{csvEscape modName.toString}\",{cohesion},{utilMed}"
    nodesHandle.flush

  IO.FS.withFile edgesPath .write fun edgesHandle => do
    edgesHandle.putStrLn "source,target,weight"
    for (sourceModule, targetModules) in mg.edges do
      let srcEsc := csvEscape sourceModule.toString
      let counts := mg.edgeCounts.find? sourceModule |>.getD {}
      for targetModule in targetModules do
        let weight := counts.find? targetModule |>.getD 0
        edgesHandle.putStrLn s!"\"{srcEsc}\",\"{csvEscape targetModule.toString}\",{weight}"
    edgesHandle.flush

  let totalEdges := mg.edges.foldl (init := 0) fun acc _ targets => acc + targets.size
  IO.eprintln s!"[Module Aggregation] Wrote {mg.nodes.size} modules and {totalEdges} inter-module edges"
  IO.eprintln s!"[Module Aggregation] Nodes file: {nodesPath}"
  IO.eprintln s!"[Module Aggregation] Edges file: {edgesPath}"

/-- Writes `mg` to `filePath` in Graphviz DOT format with edge weight labels. -/
public def writeModuleGraphToDot (mg : ModuleGraph) (filePath : System.FilePath) : IO Unit := do
  IO.eprintln s!"[Module Aggregation] Writing module graph to {filePath}"

  IO.FS.withFile filePath .write fun handle => do
    handle.putStrLn "digraph module_graph {"
    handle.putStrLn "  rankdir=LR;"
    handle.putStrLn "  node [shape=box, style=rounded];"

    for modName in mg.nodes do
      handle.putStrLn s!"  \"{dotEscape modName.toString}\";"

    for (sourceModule, targetModules) in mg.edges do
      let srcEsc := dotEscape sourceModule.toString
      let counts := mg.edgeCounts.find? sourceModule |>.getD {}
      for targetModule in targetModules do
        let weight := counts.find? targetModule |>.getD 0
        handle.putStrLn
          s!"  \"{srcEsc}\" -> \"{dotEscape targetModule.toString}\" [label=\"{weight}\"];"

    handle.putStrLn "}"
    handle.flush

  let totalEdges := mg.edges.foldl (init := 0) fun acc _ targets => acc + targets.size
  IO.eprintln s!"[Module Aggregation] Wrote {mg.nodes.size} modules and {totalEdges} inter-module edges"

end LeanGraph.Unified.Aggregation
