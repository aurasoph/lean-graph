/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Paul Lezeau, Evan Wang
-/

module

public import Cli.Basic
import LeanGraph.Export.DotFile
import LeanGraph.Export.Gexf
import LeanGraph.Export.DotFileUnified
import LeanGraph.Export.NdjsonUnified
import LeanGraph.Export.ModuleAggregation
import LeanGraph.Export.NamespaceAggregation
import LeanGraph.Graph.Filter
import LeanGraph.Graph.TransitiveClosure
import LeanGraph.Graph.TypeDeps
import LeanGraph.Graph.ProofDeps
import LeanGraph.Graph.Structures
import LeanGraph.Graph.Unified
import LeanGraph.Graph.Origin
import LeanGraph.Graph.Snapshot
import LeanGraph.Imports.LeanGraph
import LeanGraph.Imports.RequiredModules
import LeanGraph.Lean.Environment
import LeanGraph.Lean.Name
import LeanGraph.Util.CurrentModule
import Lean.Data.NameMap.AdditionalOperations

/-!
# `lake exe graph`

This is a replacement for Lean 3's `leanproject import-graph` tool.
-/

open Cli

open Lean Core System LeanGraph

/--
Build the full raw kernel graph of `env` (names-only signature edges, kernel
auxiliary edges, no docstrings), collect `DeclOrigin`s, and write an `LGSN` v1
`IndexedSnapshot` to `path`, printing its `SnapshotStats` to stdout.
-/
def exportSnapshot (env : Environment) (scopes : Array Name) (path : FilePath) : IO Unit := do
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

open IO.FS IO.Process Name in
/-- Implementation of the import graph command line program. -/
def importGraphCLI (args : Cli.Parsed) : IO UInt32 := do
  -- file extensions that should be created
  let extensions : Std.HashSet String := match args.variableArgsAs! String with
    | #[] => {"dot"}
    | outputs => outputs.foldl (fun acc (o : String) =>
      match FilePath.extension o with
       | none => acc.insert "dot"
       | some "gexf" => acc.insert "gexf"
       | some "html" => acc.insert "gexf"
       | some "ndjson" => acc.insert "ndjson"
       -- currently all other formats are handled by passing the `.dot` file to
       -- graphviz
       | some _ => acc.insert "dot" ) {}

  let to ← match args.flag? "to" with
  | some to => pure <| to.as! (Array ModuleName)
  | none => pure #[← getCurrentModule]
  let from? : Option (Array Name) := match args.flag? "from" with
  | some fr => some <| fr.as! (Array ModuleName)
  | none => none
  initSearchPath (← findSysroot)

  let includeAll := args.hasFlag "include-aux"

  unsafe Lean.enableInitializersExecution
  let env ← importModules (to.map ({module := ·})) {} (trustLevel := 1024)
    (loadExts := true) (level := .private)

  -- Binary snapshot export (`--snapshot-out <path>` or `--mode snapshot`) is a
  -- standalone action: it writes only the `.bin` snapshot and prints its stats.
  let snapshotOut? : Option String := (args.flag? "snapshot-out").map (·.as! String)
  let snapshotMode : Bool := match args.flag? "mode" with
    | some modeFlag => (modeFlag.as! String).toLower == "snapshot"
    | none => false
  if snapshotOut?.isSome || snapshotMode then
    let path : FilePath := snapshotOut?.getD "leangraph_snapshot.bin"
    let scopes : Array Name := match args.flag? "snapshot-scope" with
      | some s => s.as! (Array ModuleName)
      | none => #[LeanGraph.getModule to[0]!]
    exportSnapshot env scopes path
    return 0

  let outFiles ← try (do
    let toModule := LeanGraph.getModule to[0]!

    -- Select graph mode based on --mode flag
    let (graphInit, isConstantLevel, isUnifiedMode) ← match args.flag? "mode" with
      | some modeFlag =>
        let mode := (modeFlag.as! String).toLower
        match mode with
        | "unified" =>
          pure ({}, true, true)
        | "type-deps" | "blueprint" =>
          let ctx := { options := {}, fileName := "<input>", fileMap := default }
          let state := { env }
          let gRich ← Prod.fst <$> (CoreM.toIO (env.typeDepsGraph includeAll) ctx state)
          let g : NameMap (Array Name) := gRich.foldl (fun acc n deps => acc.insert n (deps.map Prod.fst)) {}
          pure (g, true, false)
        | "proof-deps" | "logic" =>
          let ctx := { options := {}, fileName := "<input>", fileMap := default }
          let state := { env }
          let g ← Prod.fst <$> (CoreM.toIO (env.proofDepsGraph includeAll) ctx state)
          pure (g, true, false)
        | "hierarchy" | "triangles" | "structures" =>
          let ctx := { options := {}, fileName := "<input>", fileMap := default }
          let state := { env }
          let g ← Prod.fst <$> (CoreM.toIO (env.structuresGraph includeAll) ctx state)
          pure (g, true, false)
        | "imports" | "" =>
          pure (env.importGraph, false, false)
        | other =>
          throw <| IO.userError s!"Unknown graph mode: '{other}'. Valid modes: imports, type-deps, proof-deps, hierarchy, structures, unified, snapshot"
      | none => pure (env.importGraph, false, false)

    -- Handle unified mode separately since it has a different type
    if isUnifiedMode then
      let ctx := { options := {}, fileName := "<input>", fileMap := default }
      let state := { env }
      -- The raw, unfiltered kernel graph is the default; `--readable` derives the
      -- filtered view (inclusion filter + expand-through + semantic overlays).
      let readable := args.hasFlag "readable"
      let build : CoreM LeanGraph.Types.UnifiedGraph :=
        if readable then LeanGraph.Unified.unifiedGraph env includeAll
        else LeanGraph.Unified.rawUnifiedGraph env
      let unifiedGraph ← Prod.fst <$> (CoreM.toIO build ctx state)

      -- Parse --edge-types flag
      let allowedEdgeTypes : Option (Std.HashSet String) :=
        match args.flag? "edge-types" with
        | none => none
        | some flag =>
          let types := (flag.as! String).splitOn ","
          some <| types.foldl (fun acc t => acc.insert t.trimAscii.toString) {}

      -- Write unified DOT file
      if extensions.contains "dot" then
        let dotOutputs := match args.variableArgsAs! String with
          | #[] => #["unified_graph.dot"]
          | outputs => outputs.filter (fun o =>
              match (o : FilePath).extension with
              | none | some "dot" => true
              | _ => false)
        for (output : String) in dotOutputs do
          LeanGraph.Unified.Export.writeUnifiedGraphToFile unifiedGraph ⟨output⟩ allowedEdgeTypes

      -- Write unified NDJSON file
      if extensions.contains "ndjson" then
        let ndjsonOutputs : Array String := match args.variableArgsAs! String with
          | #[] => #[]
          | outputs => outputs.filter (fun (o : String) =>
              match (o : FilePath).extension with
              | some "ndjson" => true
              | _ => false)
        for output in ndjsonOutputs do
          LeanGraph.Unified.Export.writeUnifiedGraphToNdjson unifiedGraph output allowedEdgeTypes

      if let some aggFlag := args.flag? "aggregate" then
        let aggMode := (aggFlag.as! String).toLower
        if aggMode == "module" || aggMode == "namespace" then
          IO.eprintln "[Unified] Building module-level aggregation..."
          let moduleGraph := LeanGraph.Unified.Aggregation.buildModuleGraph unifiedGraph

          -- Output module graph in requested formats
          let outputs := match args.variableArgsAs! String with
            | #[] => #[]
            | outputs => outputs.filter (fun (o : String) =>
                match (o : FilePath).extension with
                | some "csv" => true
                | some "dot" => true
                | _ => false)

          for (output : String) in outputs do
            match (output : FilePath).extension with
            | some "csv" =>
              LeanGraph.Unified.Aggregation.writeModuleGraphToCSV moduleGraph ⟨output⟩
            | some "dot" =>
              LeanGraph.Unified.Aggregation.writeModuleGraphToDot moduleGraph ⟨output⟩
            | _ => pure ()

          if aggMode == "namespace" then
            IO.eprintln "[Unified] Building namespace-level aggregation..."
            let nsGraph := LeanGraph.Unified.NamespaceAggregation.buildNamespaceGraph moduleGraph
            let basePath : String := match args.variableArgsAs! String with
              | #[] => "graph"
              | outputs =>
                let csvOuts := outputs.filter (fun (o : String) =>
                  (o : FilePath).extension == some "csv")
                match csvOuts[0]? with
                | some (p : String) =>
                  if p.endsWith ".csv" then (p.dropEnd 4).toString else p
                | none => "graph"
            LeanGraph.Unified.NamespaceAggregation.writeNamespaceGraph nsGraph basePath

      return {}  -- Return empty for GEXF (unified doesn't support GEXF yet)

    let mut graph := graphInit

    if let Option.some f := from? then
      graph := graph.downstreamOf (NameSet.ofArray f)
    let includeLean := args.hasFlag "include-lean"
    let includeStd := args.hasFlag "include-std" || includeLean
    let includeDeps := args.hasFlag "include-deps" || includeStd
    -- Note: `includeDirect` does not imply `includeDeps`!
    -- e.g. if the package contains `import Lean`, the node `Lean` will be included with
    -- `--include-direct`, but not included with `--include-deps`.
    let includeDirect := args.hasFlag "include-direct"

    -- Helper to get the module that defines a constant (for constant-level graphs)
    let getDefiningModule (n : Name) : Name :=
      (env.moduleOf? n).getD n

    -- Helper to check if a name belongs to the target package
    -- For module-level graphs: check if name has toModule as prefix
    -- For constant-level graphs: look up defining module, check if IT has toModule as prefix
    let belongsToPackage (n : Name) : Bool :=
      if isConstantLevel then
        let defModule := getDefiningModule n
        toModule.isPrefixOf defModule
      else
        toModule.isPrefixOf n

    -- Fast path: skip expensive operations when includeLean is true and we're in constant-level mode
    -- (proof-deps/type-deps), since --include-lean means "include everything"
    let skipExpensiveFiltering := includeLean && isConstantLevel
    
    -- `directDeps` contains files which are not in the package
    -- but directly imported by a file in the package
    let directDeps : NameSet := if skipExpensiveFiltering then .empty else 
      graph.foldl (init := .empty) (fun acc n deps =>
        if belongsToPackage n then
          deps.filter (!belongsToPackage ·) |>.foldl (init := acc) NameSet.insert
        else
          acc)
    
    let filter (n : Name) : Bool :=
      belongsToPackage n ||
      bif isPrefixOf `Std n then includeStd else
      bif isPrefixOf `Lean n || isPrefixOf `Init n then includeLean else
      includeDeps
    let filterDirect (n : Name) : Bool :=
      includeDirect ∧ directDeps.contains n

    -- Skip expensive filterMap when in fast path
    if !skipExpensiveFiltering then
      graph := graph.filterMap (fun n i =>
        if filter n then
          -- include node regularly
          (i.filter (fun m => filterDirect m || filter m))
        else if filterDirect n then
          -- include node as direct dependency; drop any further deps.
          some #[]
        else
          -- not included
          none)
    if args.hasFlag "exclude-meta" && !skipExpensiveFiltering then
      -- Mathlib-specific exclusion of tactics
      let filterMathlibMeta : Name → Bool := fun n => (
        isPrefixOf `Mathlib.Tactic n ∨
        isPrefixOf `Mathlib.Lean n ∨
        isPrefixOf `Mathlib.Mathport n ∨
        isPrefixOf `Mathlib.Util n)
      graph := graph.filterGraph filterMathlibMeta (replacement := `«Mathlib.Tactics»)

    -- Write DOT files directly to avoid building massive strings in memory
    -- This must be done inside withImportModules while we have access to the graph data
    if extensions.contains "dot" then
      let dotOutputs := match args.variableArgsAs! String with
        | #[] => #["import_graph.dot"]
        | outputs => outputs.filter (fun o =>
            match (o : FilePath).extension with
            | none | some "dot" => true
            | _ => false)
      for (output : String) in dotOutputs do
        IO.FS.withFile ⟨output⟩ .write fun handle =>
          writeDotGraph handle graph

    -- Create GEXF output (needed for HTML embedding, must be returned as string)
    let mut outFiles : Std.HashMap String String := {}
    if extensions.contains "gexf" then
      let graph₂ := match args.flag? "to" with
        | none => graph.filter (fun n _ => ! if to.contains `Mathlib then #[`Mathlib, `Mathlib.Tactic].contains n else to.contains n)
        | some _ => graph
      let gexfFile := Graph.toGexf graph₂ toModule env
      outFiles := outFiles.insert "gexf" gexfFile
    
    return outFiles
  )

  catch err =>
    -- TODO: try to build `to` first, so this doesn't happen
    throw <| IO.userError <| s!"{err}\nIf the error above says `object file ... does not exist`, " ++
      s!"try if `lake build {" ".intercalate (to.toList.map Name.toString)}` fixes the issue"
    throw err

  -- DOT files have already been written inside withImportModules
  -- Here we only handle GEXF, HTML, and other formats (png, svg, etc.)
  match args.variableArgsAs! String with
  | #[] => pure ()  -- DOT file already written
  | outputs => for o in outputs do
     let fp : FilePath := o
     match fp.extension with
     | none | "dot" => pure ()  -- DOT files already written
     | "gexf" => IO.FS.writeFile fp (outFiles["gexf"]!)
     | "html" =>
        let gexfFile := (outFiles["gexf"]!)
        -- use `html-template/index.html` and insert any dependencies to make it
        -- a stand-alone HTML file.
        -- note: changes in `index.html` might need to be reflected here!
        let exeDir := (FilePath.parent (← IO.appPath) |>.get!) / ".." / ".." / ".."
        let mut html ← IO.FS.readFile <| ← IO.FS.realPath ( exeDir / "html-template" / "index.html")
        for dep in (#[
            "vendor" / "sigma.min.js",
            "vendor" / "graphology.min.js",
            "vendor" / "graphology-library.min.js" ] : Array FilePath) do
          let depContent ← IO.FS.readFile <| ← IO.FS.realPath (exeDir / "html-template" / dep)
          html := html.replace s!"<script src=\"{dep}\"></script>" s!"<script>{depContent}</script>"
        -- inline the graph data
        -- note: changes in `index.html` might need to be reflected here!
        let escapedFile := gexfFile.replace "\n" "" |>.replace "\"" "\\\""
        let toFormatted : String := ", ".intercalate <| (to.map toString).toList
        html := html
          |>.replace "fetch(\"imports.gexf\").then((res) => res.text()).then(render_gexf)" s!"render_gexf(\"{escapedFile}\")"
          |>.replace "<h1>Import Graph</h1>" s!"<h1>Import Graph for {toFormatted}</h1>"
          |>.replace "<title>import graph</title>" s!"<title>import graph for {toFormatted}</title>"
        IO.FS.writeFile fp html
     | some ext => try
        -- For other formats (png, svg, etc.), we need to pipe through graphviz
        -- Read the DOT file that was already written and pipe it to graphviz
        -- Find the corresponding .dot file
        let dotPath := fp.withExtension "dot"
        let dotContent ← IO.FS.readFile dotPath
        _ ← IO.Process.output { cmd := "dot", args := #["-T" ++ ext, "-o", o] } dotContent
      catch ex =>
        IO.eprintln s!"Error occurred while writing out {fp}."
        IO.eprintln s!"Make sure you have `graphviz` installed and the file is writable."
        throw ex
  return 0

/-- Setting up command line options and help text for `lake exe graph`. -/
def graph : Cmd := `[Cli|
  graph VIA importGraphCLI; ["0.0.3"]
  "Generate representations of a Lean import graph. \
   By default generates the import graph up to `Mathlib`. \
   If you are working in a downstream project, use `lake exe graph --to MyProject`."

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


/-- `lake exe graph` -/
public def main (args : List String) : IO UInt32 :=
  graph.validate args
