/-
Copyright (c) 2024 LeanGraph Contributors. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanGraph Contributors
-/
module

public import LeanGraph.Types
import LeanGraph.Graph.Unified

open Lean
open LeanGraph.Unified
open LeanGraph.Types

/-!
# Unified Graph DOT Export

Exports unified dependency graphs to Graphviz DOT format with node metadata in a
companion CSV file (`<base>_nodes.csv`).
-/

namespace LeanGraph.Unified.Export

private def csvEscape (s : String) : String :=
  ((s.replace "\n" " ").replace "\r" " ").replace "\"" "\"\""

private def dotEscape (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\"" "\\\""

/-- Writes companion nodes CSV: `name,decl_type,module,in_degree,is_instance,is_tactic_object,docstring`. -/
private def writeNodesCSV (g : UnifiedGraph) (csvPath : System.FilePath) : IO Unit := do
  IO.eprintln s!"[Unified] Writing nodes CSV to {csvPath}"
  let inDegrees := g.inDegrees
  IO.FS.withFile csvPath .write fun csv => do
    csv.putStrLn "name,decl_type,module,in_degree,is_instance,is_tactic_object,docstring"
    for (name, declType) in g.nodeTypes do
      let nameEsc := csvEscape name.toString
      let modEsc := csvEscape (g.nodeModules.find? name |>.getD .anonymous).toString
      let deg := inDegrees.getD name 0
      let isInst := if g.nodeInstances.contains name then "true" else "false"
      let isTac := if g.nodeTacticObjects.contains name then "true" else "false"
      let doc := csvEscape (g.nodeDocstrings.find? name |>.getD "")
      csv.putStrLn
        s!"\"{nameEsc}\",\"{declType.label}\",\"{modEsc}\",{deg},{isInst},{isTac},\"{doc}\""
    csv.flush

private def writeSimpleLayer (handle : IO.FS.Handle) (kind : String)
    (edges : NameMap (Array Name)) : IO Unit := do
  for (source, targets) in edges do
    let srcEsc := dotEscape source.toString
    for target in targets do
      handle.putStrLn s!"  \"{dotEscape target.toString}\" -> \"{srcEsc}\" [kind={kind}];"

/-- Writes `g` to `filePath` in Graphviz DOT format along with a companion `_nodes.csv`. -/
public def writeUnifiedGraphToFile
    (g : UnifiedGraph)
    (filePath : System.FilePath)
    (allowedEdgeTypes : Option (Std.HashSet String) := none) : IO Unit := do
  let allow (label : String) : Bool :=
    match allowedEdgeTypes with
    | none   => true
    | some s => s.contains label

  IO.eprintln s!"[Unified] Writing unified graph to {filePath}"

  let dotStr := filePath.toString
  let csvPath : System.FilePath :=
    if dotStr.endsWith ".dot" then
      ⟨(dotStr.dropEnd 4).toString ++ "_nodes.csv"⟩
    else
      ⟨dotStr ++ "_nodes.csv"⟩
  writeNodesCSV g csvPath

  IO.FS.withFile filePath .write fun handle => do
    handle.putStrLn "digraph unified_graph {"

    IO.eprintln "[Unified DOT] Writing nodes..."
    for (name, _) in g.nodeTypes do
      handle.putStrLn s!"  \"{dotEscape name.toString}\";"

    if allow "extends" then
      IO.eprintln "[Unified DOT] Writing extends edges..."
      writeSimpleLayer handle "extends" g.extendsEdges

    if allow "field" then
      IO.eprintln "[Unified DOT] Writing field edges..."
      writeSimpleLayer handle "field" g.fieldEdges

    if allow "sig" then
      IO.eprintln "[Unified DOT] Writing signature edges..."
      for (source, targets) in g.signatureEdges do
        let srcEsc := dotEscape source.toString
        for (target, em) in targets do
          let attrs :=
            s!"kind=sig, pos={em.position.label}, bi={em.binderKind.label}, role={em.appRole.label}"
          handle.putStrLn s!"  \"{dotEscape target.toString}\" -> \"{srcEsc}\" [{attrs}];"

    if allow "proof" then
      IO.eprintln "[Unified DOT] Writing proof edges..."
      writeSimpleLayer handle "proof" g.proofEdges

    if allow "def" then
      IO.eprintln "[Unified DOT] Writing def edges..."
      writeSimpleLayer handle "def" g.defEdges

    if allow "docref" then
      IO.eprintln "[Unified DOT] Writing docref edges..."
      writeSimpleLayer handle "docref" g.docRefEdges

    handle.putStrLn "}"
    handle.flush

  let totalEdges := UnifiedGraph.totalEdgeCount g
  IO.eprintln s!"[Unified] Wrote {g.nodes.size} nodes and {totalEdges} edges"
  IO.eprintln "[Unified] Edge breakdown:"
  IO.eprintln s!"  - Extends:   {UnifiedGraph.edgeCountByType g .extends}"
  IO.eprintln s!"  - Field:     {UnifiedGraph.edgeCountByType g .field}"
  IO.eprintln s!"  - Signature: {UnifiedGraph.edgeCountByType g .signatureType}"
  IO.eprintln s!"  - Proof:     {UnifiedGraph.edgeCountByType g .proofCall}"
  IO.eprintln s!"  - Def:       {UnifiedGraph.edgeCountByType g .defCall}"
  IO.eprintln s!"  - DocRef:    {UnifiedGraph.edgeCountByType g .docRef}"

end LeanGraph.Unified.Export
