/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Paul Lezeau, Evan Wang
-/
module

import Cli.Basic
import LeanGraph.Export.DotFile
import LeanGraph.Export.Gexf
import LeanGraph.Export.DotFileUnified
import LeanGraph.Export.NdjsonUnified
import LeanGraph.Export.ModuleAggregation
import LeanGraph.Export.NamespaceAggregation
import LeanGraph.Graph.Filter
import LeanGraph.Graph.TypeDeps
import LeanGraph.Graph.ProofDeps
import LeanGraph.Graph.Structures
import LeanGraph.Graph.Unified
import LeanGraph.Graph.Origin
import LeanGraph.Graph.Snapshot
import LeanGraph.Imports.LeanGraph
import LeanGraph.Lean.Environment
import LeanGraph.Lean.Name
import LeanGraph.Util.CurrentModule
import Lean.Data.NameMap.AdditionalOperations

/-!
# `lake exe graph`

Command-line tool for generating Lean import graphs, declaration dependency graphs,
unified graphs (DOT/NDJSON/CSV), and binary `LGSN` v1 `IndexedSnapshot`s.
-/

open Cli
open Lean Core System LeanGraph

/--
Builds the full raw kernel graph of `env` (names-only signature edges, kernel
auxiliary edges, no docstrings), collects `DeclOrigin`s, and writes an `LGSN` v1
`IndexedSnapshot` to `path`, printing its `SnapshotStats` to stdout.
-/
private def exportSnapshot (env : Environment) (scopes : Array Name) (path : FilePath) : IO Unit := do
  IO.eprintln "[Snapshot] Building raw kernel graph..."
  let g := LeanGraph.Unified.buildRawKernelGraph env
    { withDocstrings := false, withSigMeta := false, withKernelAux := true }
  let names := g.nodes.toArray
  IO.eprintln s!"[Snapshot] Collecting origins for {names.size} constants..."
  let origins := LeanGraph.Origin.collectOrigins env names
  IO.eprintln "[Snapshot] Building indexed snapshot..."
  let snap := LeanGraph.Snapshot.IndexedSnapshot.build env g origins scopes
  snap.save path
  IO.println s!"Wrote LeanGraph snapshot to {path}"
  IO.println s!"Snapshot stats: {snap.stats}"

/-- Escapes a GEXF string for safe embedding inside a JS string literal in an HTML `<script>` tag. -/
private def escapeGexfForHtml (s : String) : String :=
  ((((s.replace "\\" "\\\\").replace "\n" "").replace "\r" "").replace "\"" "\\\"").replace
    "</script>" "<\\/script>"

open IO.FS IO.Process Name in
/-- Implementation of the `lake exe graph` command-line program. -/
private def importGraphCLI (args : Cli.Parsed) : IO UInt32 := do
  let outputsRaw := args.variableArgsAs! String
  let extensions : Std.HashSet String := match outputsRaw with
    | #[]     => {"dot"}
    | outputs => outputs.foldl (init := {}) fun acc (o : String) =>
      match (o : FilePath).extension with
      | none          => acc.insert "dot"
      | some "gexf"   => acc.insert "gexf"
      | some "html"   => acc.insert "gexf"
      | some "ndjson" => acc.insert "ndjson"
      | some _        => acc.insert "dot"

  let to ← match args.flag? "to" with
    | some to => pure <| to.as! (Array ModuleName)
    | none    => pure #[← getCurrentModule]
  let some firstTo := to[0]?
    | throw <| IO.userError "No target module specified (pass `--to <Module>`)."
  let from? : Option (Array Name) := (args.flag? "from").map (·.as! (Array ModuleName))
  initSearchPath (← findSysroot)

  let includeAll := args.hasFlag "include-aux"

  unsafe Lean.enableInitializersExecution
  let env ← importModules (to.map ({ module := · })) {} (trustLevel := 1024)
    (loadExts := true) (level := .private)

  -- Binary snapshot export (`--snapshot-out <path>` or `--mode snapshot`) is standalone.
  let snapshotOut? : Option String := (args.flag? "snapshot-out").map (·.as! String)
  let snapshotMode : Bool := match args.flag? "mode" with
    | some modeFlag => (modeFlag.as! String).toLower == "snapshot"
    | none          => false
  if snapshotOut?.isSome || snapshotMode then
    let path : FilePath := snapshotOut?.getD "leangraph_snapshot.bin"
    let scopes : Array Name := match args.flag? "snapshot-scope" with
      | some s => s.as! (Array ModuleName)
      | none   => #[firstTo.getRoot]
    exportSnapshot env scopes path
    return 0

  let toModule := firstTo.getRoot

  -- Select graph mode based on `--mode`.
  let (graphInit, isConstantLevel, isUnifiedMode) ← try
    match args.flag? "mode" with
    | some modeFlag =>
      let mode := (modeFlag.as! String).toLower
      match mode with
      | "unified" =>
        pure ({}, true, true)
      | "type-deps" | "blueprint" =>
        let ctx := { options := {}, fileName := "<input>", fileMap := default }
        let gRich ← Prod.fst <$> CoreM.toIO (env.typeDepsGraph includeAll) ctx { env }
        let g : NameMap (Array Name) :=
          gRich.foldl (init := {}) fun acc n deps => acc.insert n (deps.map Prod.fst)
        pure (g, true, false)
      | "proof-deps" | "logic" =>
        let ctx := { options := {}, fileName := "<input>", fileMap := default }
        let g ← Prod.fst <$> CoreM.toIO (env.proofDepsGraph includeAll) ctx { env }
        pure (g, true, false)
      | "hierarchy" | "triangles" | "structures" =>
        let ctx := { options := {}, fileName := "<input>", fileMap := default }
        let g ← Prod.fst <$> CoreM.toIO (env.structuresGraph includeAll) ctx { env }
        pure (g, true, false)
      | "imports" | "" =>
        pure (env.importGraph, false, false)
      | other =>
        throw <| IO.userError
          s!"Unknown graph mode: '{other}'. Valid modes: imports, type-deps, proof-deps, hierarchy, structures, unified, snapshot"
    | none => pure (env.importGraph, false, false)
  catch err =>
    throw <| IO.userError <| s!"{err}\nIf the error above says `object file ... does not exist`, " ++
      s!"try running `lake build {" ".intercalate (to.toList.map Name.toString)}` first."

  -- Unified mode writes its outputs directly and exits cleanly.
  if isUnifiedMode then
    for o in outputsRaw do
      match (o : FilePath).extension with
      | some "gexf" | some "html" =>
        throw <| IO.userError
          s!"Output '{o}': unified mode does not support .gexf or .html (use .dot, .ndjson, or --aggregate with .csv/.dot)."
      | _ => pure ()

    let ctx := { options := {}, fileName := "<input>", fileMap := default }
    let readable := args.hasFlag "readable"
    let build : CoreM LeanGraph.Types.UnifiedGraph :=
      if readable then LeanGraph.Unified.unifiedGraph env includeAll
      else LeanGraph.Unified.rawUnifiedGraph env
    let unifiedGraph ← Prod.fst <$> CoreM.toIO build ctx { env }

    let allowedEdgeTypes : Option (Std.HashSet String) :=
      (args.flag? "edge-types").map fun flag =>
        (flag.as! String).splitOn "," |>.foldl (init := {}) fun acc t =>
          acc.insert t.trimAscii.toString

    let aggMode? : Option String := (args.flag? "aggregate").map fun f => (f.as! String).toLower
    let isAgg := aggMode? == some "module" || aggMode? == some "namespace"

    if !isAgg && extensions.contains "dot" then
      let dotOutputs := match outputsRaw with
        | #[]     => #["unified_graph.dot"]
        | outputs => outputs.filter fun o =>
            match (o : FilePath).extension with
            | none | some "dot" => true
            | _                 => false
      for output in dotOutputs do
        LeanGraph.Unified.Export.writeUnifiedGraphToFile unifiedGraph ⟨output⟩ allowedEdgeTypes

    if extensions.contains "ndjson" then
      let ndjsonOutputs := outputsRaw.filter fun (o : String) =>
        (o : FilePath).extension == some "ndjson"
      for output in ndjsonOutputs do
        LeanGraph.Unified.Export.writeUnifiedGraphToNdjson unifiedGraph output allowedEdgeTypes

    if isAgg then
      IO.eprintln "[Unified] Building module-level aggregation..."
      let moduleGraph := LeanGraph.Unified.Aggregation.buildModuleGraph unifiedGraph
      for output in outputsRaw do
        match (output : FilePath).extension with
        | some "csv" =>
          LeanGraph.Unified.Aggregation.writeModuleGraphToCSV moduleGraph ⟨output⟩
        | some "dot" =>
          LeanGraph.Unified.Aggregation.writeModuleGraphToDot moduleGraph ⟨output⟩
        | _ => pure ()

      if aggMode? == some "namespace" then
        IO.eprintln "[Unified] Building namespace-level aggregation..."
        let nsGraph := LeanGraph.Unified.NamespaceAggregation.buildNamespaceGraph moduleGraph
        let basePath : String :=
          match (outputsRaw.filter fun (o : String) => (o : FilePath).extension == some "csv")[0]? with
          | some p => if p.endsWith ".csv" then (p.dropEnd 4).toString else p
          | none   => "graph"
        LeanGraph.Unified.NamespaceAggregation.writeNamespaceGraph nsGraph basePath

    return 0

  -- Non-unified modes (imports, type-deps, proof-deps, structures)
  let mut graph := graphInit

  if let some f := from? then
    graph := graph.downstreamOf (NameSet.ofArray f)
  let includeLean := args.hasFlag "include-lean"
  let includeStd := args.hasFlag "include-std" || includeLean
  let includeDeps := args.hasFlag "include-deps" || includeStd
  -- Note: `includeDirect` does not imply `includeDeps`.
  let includeDirect := args.hasFlag "include-direct"

  let belongsToPackage (n : Name) : Bool :=
    if isConstantLevel then
      toModule.isPrefixOf ((env.moduleOf? n).getD n)
    else
      toModule.isPrefixOf n

  let skipExpensiveFiltering := includeLean && isConstantLevel

  let directDeps : NameSet :=
    if skipExpensiveFiltering then ∅
    else
      graph.foldl (init := ∅) fun acc n deps =>
        if belongsToPackage n then
          deps.foldl (init := acc) fun a d => if belongsToPackage d then a else a.insert d
        else
          acc

  let filter (n : Name) : Bool :=
    belongsToPackage n ||
    bif isPrefixOf `Std n then includeStd else
    bif isPrefixOf `Lean n || isPrefixOf `Init n then includeLean else
    includeDeps
  let filterDirect (n : Name) : Bool :=
    includeDirect && directDeps.contains n

  if !skipExpensiveFiltering then
    graph := graph.filterMap fun n deps =>
      if filter n then
        some (deps.filter fun m => filterDirect m || filter m)
      else if filterDirect n then
        some #[]
      else
        none

  if args.hasFlag "exclude-meta" && !skipExpensiveFiltering then
    let filterMathlibMeta : Name → Bool := fun n =>
      isPrefixOf `Mathlib.Tactic n ||
      isPrefixOf `Mathlib.Lean n ||
      isPrefixOf `Mathlib.Mathport n ||
      isPrefixOf `Mathlib.Util n
    graph := graph.filterGraph filterMathlibMeta (replacement := `«Mathlib.Tactics»)

  -- Write DOT outputs (including intermediate `.dot` files required by Graphviz targets).
  if extensions.contains "dot" then
    let mut dotTargets : Array FilePath := #[]
    let mut dotSeen : Std.HashSet String := {}
    let addTarget (p : FilePath) (arr : Array FilePath) (seen : Std.HashSet String) :=
      let (has, seen') := seen.containsThenInsert p.toString
      if has then (arr, seen') else (arr.push p, seen')
    match outputsRaw with
    | #[] =>
      (dotTargets, dotSeen) := addTarget ⟨"import_graph.dot"⟩ dotTargets dotSeen
    | outputs =>
      for o in outputs do
        let fp : FilePath := o
        match fp.extension with
        | none | some "dot" =>
          (dotTargets, dotSeen) := addTarget fp dotTargets dotSeen
        | some "gexf" | some "html" | some "ndjson" => pure ()
        | some _ =>
          (dotTargets, dotSeen) := addTarget (fp.withExtension "dot") dotTargets dotSeen
    for target in dotTargets do
      IO.FS.withFile target .write fun handle =>
        writeDotGraph handle graph

  let gexfContent? : Option String :=
    if extensions.contains "gexf" then
      let graph₂ := match args.flag? "to" with
        | none =>
          graph.filter fun n _ =>
            !(if to.contains `Mathlib then #[`Mathlib, `Mathlib.Tactic].contains n
              else to.contains n)
        | some _ => graph
      some (Graph.toGexf graph₂ toModule env)
    else
      none

  for o in outputsRaw do
    let fp : FilePath := o
    match fp.extension with
    | none | some "dot" => pure ()
    | some "gexf" =>
      let some gexf := gexfContent?
        | throw <| IO.userError s!"Internal error: GEXF output was not generated for {fp}."
      IO.FS.writeFile fp gexf
    | some "html" =>
      let some gexfFile := gexfContent?
        | throw <| IO.userError s!"Internal error: GEXF output was not generated for {fp}."
      let some parentDir := FilePath.parent (← IO.appPath)
        | throw <| IO.userError "Unable to determine executable parent directory for HTML template."
      let exeDir := parentDir / ".." / ".." / ".."
      let mut html ← IO.FS.readFile <| ← IO.FS.realPath (exeDir / "html-template" / "index.html")
      for dep in (#[
          "vendor" / "sigma.min.js",
          "vendor" / "graphology.min.js",
          "vendor" / "graphology-library.min.js"] : Array FilePath) do
        let depContent ← IO.FS.readFile <| ← IO.FS.realPath (exeDir / "html-template" / dep)
        html := html.replace s!"<script src=\"{dep}\"></script>" s!"<script>{depContent}</script>"
      let escapedFile := escapeGexfForHtml gexfFile
      let toFormatted : String := ", ".intercalate (to.map toString).toList
      html := html
        |>.replace "fetch(\"imports.gexf\").then((res) => res.text()).then(render_gexf)"
            s!"render_gexf(\"{escapedFile}\")"
        |>.replace "<h1>Import Graph</h1>" s!"<h1>Import Graph for {toFormatted}</h1>"
        |>.replace "<title>import graph</title>" s!"<title>import graph for {toFormatted}</title>"
      IO.FS.writeFile fp html
    | some "ndjson" =>
      throw <| IO.userError s!"Output '{fp}': .ndjson is only supported with `--mode unified`."
    | some ext =>
      try
        let dotPath := fp.withExtension "dot"
        let dotContent ← IO.FS.readFile dotPath
        let out ← IO.Process.output { cmd := "dot", args := #["-T" ++ ext, "-o", o] } dotContent
        if out.exitCode != 0 then
          throw <| IO.userError s!"graphviz `dot` exited with {out.exitCode}: {out.stderr}"
      catch ex =>
        IO.eprintln s!"Error occurred while writing out {fp}."
        IO.eprintln "Make sure you have `graphviz` installed and the file is writable."
        throw ex
  return 0

/-- Command-line specification and help text for `lake exe graph`. -/
private def graph : Cmd := `[Cli|
  graph VIA importGraphCLI; ["0.0.3"]
  "Generate representations of a Lean import or dependency graph. \
   By default generates the import graph for the current package's root module. \
   Use `--to MyProject` to target another module."

  FLAGS:
    "mode" : String;           "Graph mode: 'imports' (default), 'type-deps'/'blueprint', 'proof-deps'/'logic', 'hierarchy'/'triangles'/'structures', 'unified', 'snapshot' (same as --snapshot-out leangraph_snapshot.bin)."
    "snapshot-out" : String;   "Export the full raw kernel graph as a binary LGSN v1 IndexedSnapshot to this path (e.g. graph.bin), print SnapshotStats, and exit. Ignores other outputs."
    "snapshot-scope" : Array ModuleName; "With --snapshot-out / --mode snapshot: editable scope prefixes stored in the snapshot (used by affectedModules). Default: the root of the first --to module."
    "readable";                "For unified mode: emit the filtered, human-readable view (inclusion filter + expand-through + structure/docref overlays). Default: the raw, unfiltered kernel dependency graph (all constants; faithful getUsedConstants edges)."
    "include-aux";             "EXHAUSTIVE MODE: Include all declarations (auto-generated, private, internal, etc.). Default (without flag): human-written declarations only."
    "edge-types" : String;     "For unified mode: comma-separated edge types to include. Valid: extends,field,sig,proof,def,docref. Default: all."
    "aggregate" : String;      "For unified mode: aggregate to a coarser level. 'module' groups by source file (CSV or DOT). 'namespace' also adds depth-2 namespace grouping (CSV only)."
    "to" : Array ModuleName;   "Only show the upstream imports of the specified modules."
    "from" : Array ModuleName; "Only show the downstream dependencies of the specified modules."
    "exclude-meta";            "Exclude any files starting with `Mathlib.[Tactic|Lean|Util|Mathport]`."
    "include-direct";          "Include directly imported files from other libraries"
    "include-deps";            "Include used files from other libraries (not including Lean itself and `std`)"
    "include-std";             "Include used files from the Lean standard library (implies `--include-deps`)"
    "include-lean";            "Include used files from Lean itself (implies `--include-deps` and `--include-std`)"

  ARGS:
    ...outputs : String;  "Filename(s) for the output. \
      If none are specified, generates `import_graph.dot`. \
      Automatically chooses the format based on the file extension. \
      Currently supported formats are `.dot`, `.gexf`, `.ndjson`, `.html`, \
      and if you have `graphviz` installed then any supported output format is allowed. \
      For unified mode: `.ndjson` outputs newline-delimited JSON (streaming-friendly), \
      `.dot` outputs graph visualization with companion `.csv` metadata."
]

/-- Entry point for `lake exe graph`. -/
public def main (args : List String) : IO UInt32 :=
  graph.validate args
