/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/
module

public import LeanGraph.Types
import Lean.Data.Json

open Lean
open LeanGraph.Types

/-!
# Unified Graph NDJSON Export

Exports unified dependency graphs to NDJSON format (newline-delimited JSON).
Each line is a JSON object representing a declaration with its metadata and
outgoing dependency edges.
-/

namespace LeanGraph.Unified.Export

private def edgesToJson (edgeMap : NameMap (Array Name)) (kind : String) (name : Name) :
    Array Json :=
  match edgeMap.find? name with
  | none         => #[]
  | some targets => targets.map fun target =>
      Json.mkObj [("target", Json.str target.toString), ("kind", Json.str kind)]

private def sigEdgesToJson (edgeMap : NameMap (Array (Name × SigEdgeMeta))) (name : Name) :
    Array Json :=
  match edgeMap.find? name with
  | none         => #[]
  | some targets => targets.map fun (target, em) =>
      Json.mkObj [
        ("target",   Json.str target.toString),
        ("kind",     Json.str "sig"),
        ("position", Json.str em.position.label),
        ("binder",   Json.str em.binderKind.label),
        ("role",     Json.str em.appRole.label),
        ("via_proj", Json.bool em.viaProj)
      ]

private def buildEdgesJson (name : Name)
    (g : UnifiedGraph) (allowedEdgeTypes : Option (Std.HashSet String)) :
    Array Json :=
  let allow (label : String) : Bool :=
    match allowedEdgeTypes with
    | none   => true
    | some s => s.contains label

  (if allow "extends" then edgesToJson g.extendsEdges "extends" name else #[]) ++
  (if allow "field"   then edgesToJson g.fieldEdges   "field"   name else #[]) ++
  (if allow "sig"     then sigEdgesToJson g.signatureEdges       name else #[]) ++
  (if allow "proof"   then edgesToJson g.proofEdges   "proof"   name else #[]) ++
  (if allow "def"     then edgesToJson g.defEdges     "def"     name else #[]) ++
  (if allow "docref"  then edgesToJson g.docRefEdges  "docref"  name else #[])

/-- Writes `g` to `filePath` in newline-delimited JSON (NDJSON) format. -/
public def writeUnifiedGraphToNdjson
    (g : UnifiedGraph)
    (filePath : System.FilePath)
    (allowedEdgeTypes : Option (Std.HashSet String) := none) : IO Unit := do
  IO.eprintln s!"[Unified NDJSON] Writing unified graph to {filePath}"

  let inDegrees := g.inDegrees
  let (nodeCount, edgeCount) ← IO.FS.withFile filePath .write fun handle => do
    let mut nodeCount := 0
    let mut edgeCount := 0
    for (name, declType) in g.nodeTypes do
      let modName := (g.nodeModules.find? name |>.getD .anonymous).toString
      let deg := inDegrees.getD name 0
      let doc := g.nodeDocstrings.find? name |>.getD ""
      let edges := buildEdgesJson name g allowedEdgeTypes
      edgeCount := edgeCount + edges.size

      let nodeJson : Json := Json.mkObj [
        ("name",             Json.str name.toString),
        ("decl_type",        Json.str declType.label),
        ("module",           Json.str modName),
        ("in_degree",        Json.num deg),
        ("is_instance",      Json.bool (g.nodeInstances.contains name)),
        ("is_tactic_object", Json.bool (g.nodeTacticObjects.contains name)),
        ("docstring",        Json.str doc),
        ("edges",            Json.arr edges)
      ]

      handle.putStrLn (Json.compress nodeJson)
      nodeCount := nodeCount + 1

      if nodeCount % 10000 == 0 then
        IO.eprintln s!"[Unified NDJSON] Processed {nodeCount} nodes..."

    handle.flush
    return (nodeCount, edgeCount)

  IO.eprintln s!"[Unified NDJSON] Wrote {nodeCount} nodes and {edgeCount} edges"
  IO.eprintln s!"[Unified NDJSON] File: {filePath}"

end LeanGraph.Unified.Export
