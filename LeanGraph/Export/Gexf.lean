/-
Copyright (c) 2024 Jon Eugster. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Eugster
-/
module

public import Lean.Data.NameMap.Basic
public import Lean.Environment
import Lean.Meta.Match.MatcherInfo
import LeanGraph.Graph.Origin

open Lean

/-!
# GEXF Format Export

Export dependency graphs to GEXF (Graph Exchange XML Format).

GEXF is a standardized format for network visualization tools like Gephi,
enabling interactive exploration of large dependency networks.
-/

namespace LeanGraph

/--
Filter Lean internal declarations: the shared `LeanGraph.Origin.isBlackListedDecl`
(private-aware internal details, kernel auxiliaries, matchers) plus a few
GEXF-specific exclusions (`sorryAx`, `*.inj`, `*.noConfusionType`).
-/
private def isBlackListed (env : Environment) (declName : Name) : Bool :=
  declName == ``sorryAx
  || declName matches .str _ "inj"
  || declName matches .str _ "noConfusionType"
  || _root_.LeanGraph.Origin.isBlackListedDecl env declName

/-- Get number of non-blacklisted declarations per file. -/
private def getNumberOfDeclsPerFile (env : Environment) : NameMap Nat :=
  env.constants.fold (init := {}) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      match env.header.moduleNames[idx.toNat]? with
      | none => acc
      | some mod =>
        if isBlackListed env n then acc else acc.insert mod ((acc.getD mod 0) + 1)

/-- Gexf template for a node in th graph. -/
private def Gexf.nodeTemplate (n module : Name) (size : Nat) := s!"<node id=\"{n}\" label=\"{n}\"><attvalues><attvalue for=\"0\" value=\"{size}\" /><attvalue for=\"1\" value=\"{module.isPrefixOf n}\" /></attvalues></node>\n          "

/-- Gexf template for an edge in the graph -/
private def Gexf.edgeTemplate (source target : Name) := s!"<edge source=\"{source}\" target=\"{target}\" id=\"{source}--{target}\" />\n          "

open Gexf in
/-- Creates a `.gexf` file of the graph, see https://gexf.net/

Metadata can be stored in forms of attributes, currently we record the following:
* `decl_count` (Nat): number of declarations in the file
* `in_module` (Bool): whether the file belongs to the main module
  (used to strip the first part of the name when displaying).
-/
public def Graph.toGexf (graph : NameMap (Array Name)) (module : Name) (env : Environment) : String :=
  let sizes : NameMap Nat := getNumberOfDeclsPerFile env
  let nodes : String := graph.foldl (fun acc n _ => acc ++ nodeTemplate n module (sizes.getD n 0)) ""
  let edges : String := graph.foldl (fun acc n i => acc ++ (i.foldl (fun b j => b ++ edgeTemplate j n) "")) ""
  s!"<?xml version='1.0' encoding='utf-8'?>
    <gexf xmlns=\"http://www.gexf.net/1.2draft\" xmlns:xsi=\"http://www.w3.org/2001/XMLSchema-instance\" xsi:schemaLocation=\"http://www.gexf.net/1.2draft http://www.gexf.net/1.2draft/gexf.xsd\" version=\"1.2\">
      <meta>
        <creator>Lean LeanGraph</creator>
      </meta>
      <graph defaultedgetype=\"directed\" mode=\"static\" name=\"\">
        <attributes mode=\"static\" class=\"node\">
          <attribute id=\"0\" title=\"decl_count\" type=\"long\" />
          <attribute id=\"1\" title=\"in_module\" type=\"boolean\" />
        </attributes>
        <nodes>
          {nodes.trimAscii}
        </nodes>
        <edges>
          {edges.trimAscii}
        </edges>
      </graph>
    </gexf>
    "
