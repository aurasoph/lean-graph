/-
Copyright (c) 2024 Jon Eugster. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Eugster
-/
module

public import Lean.Data.NameMap.Basic
public import Lean.Environment
import LeanGraph.Graph.Origin
import LeanGraph.Lean.Environment

open Lean

/-!
# GEXF Format Export

Exports dependency graphs to GEXF (Graph Exchange XML Format), a standard format
for network visualization tools such as Gephi.
-/

namespace LeanGraph

/--
Filters Lean internal declarations: the shared `LeanGraph.Origin.isBlackListedDecl`
(private-aware internal details, kernel auxiliaries, matchers) plus GEXF-specific
exclusions (`sorryAx`, `*.inj`, `*.noConfusionType`).
-/
private def isBlackListed (env : Environment) (declName : Name) : Bool :=
  declName == ``sorryAx
  || declName matches .str _ "inj"
  || declName matches .str _ "noConfusionType"
  || _root_.LeanGraph.Origin.isBlackListedDecl env declName

/-- Returns the number of non-blacklisted declarations per module in `env`. -/
private def getNumberOfDeclsPerFile (env : Environment) : Std.HashMap Name Nat :=
  env.constants.fold (init := {}) fun acc n _ =>
    match env.moduleOf? n with
    | none     => acc
    | some mod =>
      if isBlackListed env n then acc
      else acc.alter mod fun c? => some (c?.getD 0 + 1)

/-- Escapes XML special characters for safe embedding in GEXF attributes. -/
private def xmlEscape (s : String) : String :=
  ((((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;").replace
    "'" "&apos;"

/-- GEXF XML element for a node in the graph. -/
private def Gexf.nodeTemplate (n module : Name) (size : Nat) : String :=
  let esc := xmlEscape n.toString
  s!"<node id=\"{esc}\" label=\"{esc}\"><attvalues><attvalue for=\"0\" value=\"{size}\" /><attvalue for=\"1\" value=\"{module.isPrefixOf n}\" /></attvalues></node>\n          "

/-- GEXF XML element for a directed edge in the graph. -/
private def Gexf.edgeTemplate (source target : Name) : String :=
  let srcEsc := xmlEscape source.toString
  let tgtEsc := xmlEscape target.toString
  s!"<edge source=\"{srcEsc}\" target=\"{tgtEsc}\" id=\"{srcEsc}--{tgtEsc}\" />\n          "

open Gexf in
/--
Creates a `.gexf` XML document for `graph` (see <https://gexf.net/>).

Records per-node attributes:
* `decl_count` (`Nat`): number of non-blacklisted declarations in the module.
* `in_module` (`Bool`): whether the module has `module` as a prefix.
-/
public def Graph.toGexf (graph : NameMap (Array Name)) (module : Name) (env : Environment) : String :=
  let sizes : Std.HashMap Name Nat := getNumberOfDeclsPerFile env
  let nodes : String :=
    graph.foldl (init := "") fun acc n _ => acc ++ nodeTemplate n module (sizes.getD n 0)
  let edges : String :=
    graph.foldl (init := "") fun acc n deps =>
      deps.foldl (init := acc) fun b dep => b ++ edgeTemplate dep n
  s!"<?xml version='1.0' encoding='utf-8'?>
    <gexf xmlns=\"http://www.gexf.net/1.2draft\" xmlns:xsi=\"http://www.w3.org/2001/XMLSchema-instance\" xsi:schemaLocation=\"http://www.gexf.net/1.2draft http://www.gexf.net/1.2draft/gexf.xsd\" version=\"1.2\">
      <meta>
        <creator>LeanGraph</creator>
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

end LeanGraph
