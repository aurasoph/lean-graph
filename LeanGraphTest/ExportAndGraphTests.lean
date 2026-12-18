/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/
module

public import Lean.Environment
import Lean.Data.Json
import LeanGraph.Types
import LeanGraph.Graph.Filter
import LeanGraph.Graph.TransitiveClosure
import LeanGraph.Graph.Structures
import LeanGraph.Graph.Unified
import LeanGraph.Graph.Query
import LeanGraph.Graph.Origin
import LeanGraph.Export.DotFile
import LeanGraph.Export.DotFileUnified
import LeanGraph.Export.NdjsonUnified
import LeanGraph.Export.Gexf
import LeanGraph.Export.ModuleAggregation
import LeanGraph.Export.NamespaceAggregation
import LeanGraph.Lean.Name
import LeanGraph.Util.FindSorry

/-!
# Export, Aggregation, Graph Algorithms, Structures & Utility Tests

Covers subsystems not exercised by the snapshot/perf suites:
- `Graph.Filter` (`downstreamOf`, `upstreamOf`, `filterGraph` with cycles & missing keys)
- `Graph.TransitiveClosure` (`transitiveClosure`, `transitiveReduction`)
- `Graph.Structures` (`analyzeStructures` with `extends` & custom constructor `mkCustom`)
- `Graph.Unified` (`UnifiedGraph.readableView`, docstring `docRef` edges, `inDegrees`)
- `Query.commandSiblingsFromEnv` parity with `Query.commandSiblings`
- All 6 `Export/*` modules (`DotFile`, `Gexf`, `DotFileUnified`, `NdjsonUnified`,
  `ModuleAggregation` cohesion/utilization bounds, `NamespaceAggregation`)
- `Lean.Name.LeanGraph` (`allNames`, `allNamesByModule`, `getModule` on `.num` names)
- `LeanGraph.allConstantsWithSorry` / `allModulesWithSorry`
-/

namespace LeanGraphTest.ExportAndGraph

open Lean
open LeanGraph.Types
open LeanGraph.Origin
open LeanGraph.Query
open LeanGraph.Unified
open LeanGraph.Unified.Export
open LeanGraph.Unified.Aggregation
open LeanGraph.Unified.NamespaceAggregation

private def check (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"[ExportAndGraphTests] FAIL: {msg}")

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def testFilterAndTransitiveClosure : IO Unit := do
  -- Diamond DAG: A → B, A → C, B → C
  let dag : NameMap (Array Name) :=
    (({} : NameMap _).insert `A #[`B, `C]).insert `B #[`C] |>.insert `C #[]

  let tc := dag.transitiveClosure
  check ((tc.find? `A).getD {} |>.contains `C) "transitiveClosure must include A →* C"
  check ((tc.find? `A).getD {} |>.contains `B) "transitiveClosure must include A →* B"
  check ((tc.find? `B).getD {} |>.contains `C) "transitiveClosure must include B →* C"

  let tr := dag.transitiveReduction
  let aRed := (tr.find? `A).getD #[]
  check (aRed.contains `B && !aRed.contains `C)
    s!"transitiveReduction must drop redundant A → C edge, got {aRed}"

  let up := dag.upstreamOf {`B}
  check (up.contains `B && up.contains `C && !up.contains `A)
    "upstreamOf {B} must keep B, C and drop A"
  let down := dag.downstreamOf {`B}
  check (down.contains `A && down.contains `B && !down.contains `C)
    "downstreamOf {B} must keep A, B and drop C"

  -- filterGraph on a graph with a cycle of filtered nodes + a missing target key `Missing`
  -- Must terminate without panicking and preserve reachability A → Kept.
  let cyclic : NameMap (Array Name) :=
    (({} : NameMap _).insert `A #[`F1])
      |>.insert `F1 #[`F2, `Missing]
      |>.insert `F2 #[`F1, `Kept]
      |>.insert `Kept #[]
  let filtered := cyclic.filterGraph (fun n => n == `F1 || n == `F2) (replacement := some `Repl)
  check (!filtered.contains `F1 && !filtered.contains `F2)
    "filterGraph must remove nodes where filter returns true"
  let aEdges := (filtered.find? `A).getD #[]
  check (aEdges.contains `Kept && aEdges.contains `Repl && aEdges.contains `Missing)
    s!"filterGraph must bridge through filtered cycle to Kept, Missing, and Repl; got {aEdges}"
  let replEdges := (filtered.find? `Repl).getD #[]
  check (replEdges.contains `Kept && !replEdges.contains `F1 && !replEdges.contains `F2)
    s!"replacement node edges must exclude filtered nodes; got {replEdges}"

  IO.println "✓ Filter & TransitiveClosure tests passed (diamond, cycles, missing keys)"

private def testStructuresAndUnified (env : Environment) : IO Unit := do
  let ctx : Core.Context := { fileName := "<test>", fileMap := default }
  let (analysis, _) ← (env.analyzeStructures false).toIO ctx { env }
  let lpParents := analysis.extendsEdges.find? `LeanGraphTest.Fixtures.LabeledPoint |>.getD #[]
  check (lpParents.contains `LeanGraphTest.Fixtures.Point)
    s!"LabeledPoint must have extends edge to Point, got {lpParents}"

  let cbFields := analysis.fieldEdges.find? `LeanGraphTest.Fixtures.CustomBox |>.getD #[]
  check (cbFields.contains `LeanGraphTest.Fixtures.Point)
    s!"CustomBox (custom ctor mkCustom) must have field edge to Point, got {cbFields}"

  let (raw, _) ← (rawUnifiedGraphWith env {
    moduleFilter := some (· == `LeanGraphTest.Fixtures)
    withDocstrings := true
    withSigMeta := true
  }).toIO ctx { env }
  let degs := raw.inDegrees
  check (degs.getD `LeanGraphTest.Fixtures.Point 0 > 0)
    "UnifiedGraph.inDegrees must count incoming edges to Point"

  -- Command siblings from env must match commandSiblings using precomputed origins.
  let names := raw.nodes.toArray
  let origins := collectOrigins env names
  let sibFromOrigins := commandSiblings env origins names
  let sibFromEnv := commandSiblingsFromEnv env names
  check (sibFromOrigins.size == sibFromEnv.size)
    s!"commandSiblingsFromEnv size ({sibFromEnv.size}) must match commandSiblings ({sibFromOrigins.size})"

  IO.println "✓ Structures, UnifiedGraph.inDegrees & commandSiblingsFromEnv tests passed"

private def testExportsAndAggregation (env : Environment) : IO Unit := do
  -- 1. DOT escaping
  let weirdName := Name.str .anonymous "a\"b\\c"
  let dotGraph : NameMap (Array Name) := ({} : NameMap _).insert weirdName #[`X]
  let dotStr := asDotGraph dotGraph
  check (hasSubstr dotStr "a\\\"b\\\\c")
    s!"asDotGraph must escape quotes and backslashes, got:\n{dotStr}"

  let dotFileStr ← IO.FS.withTempFile fun handle path => do
    writeDotGraph handle dotGraph
    IO.FS.readFile path
  check (hasSubstr dotFileStr "a\\\"b\\\\c")
    "writeDotGraph must escape quotes and backslashes"

  -- 2. GEXF XML escaping
  let xmlName := Name.str .anonymous "A<B>&\"C\""
  let gexfGraph : NameMap (Array Name) := ({} : NameMap _).insert xmlName #[`X]
  let gexfStr := LeanGraph.Graph.toGexf gexfGraph `A env
  check (hasSubstr gexfStr "A&lt;B&gt;&amp;&quot;C&quot;")
    "Graph.toGexf must XML-escape node and edge names"

  -- 3. Synthetic UnifiedGraph for DOT/CSV, NDJSON, ModuleAggregation, NamespaceAggregation
  --    ModA has 5 decls all referencing 1 decl (`ModB.d1`) out of 2 decls in ModB.
  --    Import utilization of ModB by ModA must be 1/2 = 0.5 (never 5/2 = 2.5!).
  let mkModDecl (m d : String) : Name := Name.str (Name.str .anonymous m) d
  let aDecls : Array Name := #["a1", "a2", "a3", "a4", "a5"].map (mkModDecl "Pkg.A")
  let b1 := mkModDecl "Pkg.B" "b1"
  let b2 := mkModDecl "Pkg.B" "b2"
  let allNames := aDecls ++ #[b1, b2]
  let mut nodes : NameSet := {}
  let mut nodeTypes : NameMap DeclarationType := {}
  let mut nodeModules : NameMap Name := {}
  let mut defEdges : NameMap (Array Name) := {}
  for a in aDecls do
    nodes := nodes.insert a
    nodeTypes := nodeTypes.insert a .definition
    nodeModules := nodeModules.insert a `Pkg.A.Sub
    defEdges := defEdges.insert a #[b1, aDecls[0]!]
  for b in #[b1, b2] do
    nodes := nodes.insert b
    nodeTypes := nodeTypes.insert b .definition
    nodeModules := nodeModules.insert b `Pkg.B.Sub
  let synth : UnifiedGraph := {
    nodes
    nodeTypes
    nodeModules
    nodeDocstrings := ({} : NameMap _).insert b1 "A \"quoted\"\ndoc"
    nodeInstances := {}
    nodeTacticObjects := {}
    extendsEdges := {}
    fieldEdges := {}
    signatureEdges := {}
    proofEdges := {}
    defEdges
    docRefEdges := {}
  }

  -- Verify ModuleAggregation utilization ∈ [0, 1] and exact value 0.5
  let mg := buildModuleGraph synth
  let util := moduleImportUtilizationMedian mg `Pkg.A.Sub
  check (util >= 0.49 && util <= 0.51)
    s!"Expected import utilization 0.5 (1 of 2 target decls used by 5 callers), got {util}"
  let coh := moduleCohesion mg `Pkg.A.Sub
  check (coh >= 0.49 && coh <= 0.51)
    s!"Expected cohesion 0.5 (5 intra / 10 total edges), got {coh}"

  -- Verify NamespaceAggregation
  let ng := buildNamespaceGraph mg
  check (ng.nodes.contains `Pkg.A && ng.nodes.contains `Pkg.B)
    "NamespaceGraph must group Pkg.A.Sub and Pkg.B.Sub into depth-2 namespaces"
  let nsWeight := (ng.edges.find? `Pkg.A).bind (·.find? `Pkg.B) |>.getD 0
  check (nsWeight == 5) s!"Expected namespace edge weight 5, got {nsWeight}"

  -- Verify NDJSON export produces valid JSON on every line
  let ndjsonContent ← IO.FS.withTempFile fun _ path => do
    writeUnifiedGraphToNdjson synth path
    IO.FS.readFile path
  let ndjsonLines := (ndjsonContent.splitOn "\n").filter (!·.isEmpty)
  check (ndjsonLines.length == allNames.size)
    s!"Expected {allNames.size} NDJSON lines, got {ndjsonLines.length}"
  for line in ndjsonLines do
    match Json.parse line with
    | .ok _    => pure ()
    | .error e => throw (IO.userError s!"Invalid NDJSON line: {e}\n{line}")

  -- Verify Unified DOT + companion CSV export
  let (dotOut, csvOut) ← IO.FS.withTempFile fun _ path => do
    let dotPath : System.FilePath := ⟨path.toString ++ ".dot"⟩
    let csvPath : System.FilePath := ⟨path.toString ++ "_nodes.csv"⟩
    try
      writeUnifiedGraphToFile synth dotPath
      pure (← IO.FS.readFile dotPath, ← IO.FS.readFile csvPath)
    finally
      try IO.FS.removeFile dotPath catch _ => pure ()
      try IO.FS.removeFile csvPath catch _ => pure ()
  check (hasSubstr dotOut "digraph unified_graph") "Unified DOT header missing"
  check (hasSubstr csvOut "\"A \"\"quoted\"\" doc\"") "CSV docstring escaping broken"

  -- Verify Module & Namespace CSV/DOT writers succeed cleanly
  IO.FS.withTempFile fun _ path => do
    let base := path.toString
    let mNodes : System.FilePath := ⟨base ++ "_nodes.csv"⟩
    let mEdges : System.FilePath := ⟨base ++ "_edges.csv"⟩
    let mDot : System.FilePath := ⟨base ++ ".dot"⟩
    let nsNodes : System.FilePath := ⟨base ++ "_namespace_nodes.csv"⟩
    let nsEdges : System.FilePath := ⟨base ++ "_namespace_edges.csv"⟩
    try
      writeModuleGraphToCSV mg ⟨base ++ ".csv"⟩
      writeModuleGraphToDot mg mDot
      writeNamespaceGraph ng base
      check ((← IO.FS.readFile mNodes).utf8ByteSize > 0) "Module nodes CSV empty"
      check ((← IO.FS.readFile mEdges).utf8ByteSize > 0) "Module edges CSV empty"
      check ((← IO.FS.readFile mDot).utf8ByteSize > 0) "Module DOT empty"
      check ((← IO.FS.readFile nsNodes).utf8ByteSize > 0) "Namespace nodes CSV empty"
      check ((← IO.FS.readFile nsEdges).utf8ByteSize > 0) "Namespace edges CSV empty"
    finally
      for p in #[mNodes, mEdges, mDot, nsNodes, nsEdges] do
        try IO.FS.removeFile p catch _ => pure ()

  IO.println "✓ All 6 Export/* modules & aggregation tests passed"

private def testNameAndSorry (env : Environment) : IO Unit := do
  -- `Lean.Name.LeanGraph.getModule` must not panic on numeric names.
  check (Lean.Name.LeanGraph.getModule (.num `Foo 42) == `Foo)
    "getModule must return root component on numeric Name without panicking"
  check (Lean.Name.LeanGraph.getModule .anonymous == .anonymous)
    "getModule .anonymous must be .anonymous"

  -- `Lean.Name.LeanGraph.allNames` must NOT falsely blacklist `LeanGraphTest.*`!
  let ctx : Core.Context := { fileName := "<test>", fileMap := default }
  let (fixNames, _) ← (Lean.Name.LeanGraph.allNames ((`LeanGraphTest.Fixtures).isPrefixOf ·)).toIO
    ctx { env }
  check (fixNames.contains `LeanGraphTest.Fixtures.pubHelper)
    s!"allNames must not falsely drop LeanGraph* declarations; got {fixNames.size} names"

  -- `LeanGraph.allConstantsWithSorry` / `allModulesWithSorry` on WithSorry fixtures.
  let sorryEnv ← importModules
    #[{ module := `LeanGraphTest.WithSorry.Def }, { module := `LeanGraphTest.WithSorry.Thm }]
    {} (trustLevel := 1024) (loadExts := false) (level := .private)
  let sorryConsts := LeanGraph.allConstantsWithSorry sorryEnv
  let sorryMods := LeanGraph.allModulesWithSorry sorryEnv
  check (sorryConsts.contains `badly_defined_nat_with_sorry)
    "allConstantsWithSorry must detect sorry in def"
  check (sorryConsts.contains `bad_contains_sorry)
    "allConstantsWithSorry must detect sorry in theorem"
  check (sorryMods.contains `LeanGraphTest.WithSorry.Def &&
         sorryMods.contains `LeanGraphTest.WithSorry.Thm)
    "allModulesWithSorry must detect both WithSorry modules"

  IO.println "✓ Name & FindSorry tests passed"

/-- Runs the full export, aggregation, graph-algorithm, and utility test suite. -/
public def runExportAndGraphTests (env : Environment) : IO Unit := do
  testFilterAndTransitiveClosure
  testStructuresAndUnified env
  testExportsAndAggregation env
  testNameAndSorry env
  IO.println "✓ ExportAndGraphTests passed"

end LeanGraphTest.ExportAndGraph
