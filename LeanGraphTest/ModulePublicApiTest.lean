/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/
module

public import LeanGraph

/-!
# Public API `module` Test

This file intentionally uses ONLY `public import LeanGraph` (zero `import all`,
zero extra `Lean` imports) to verify that downstream `module` consumers can
access every public LeanGraph type, classifier, graph builder, origin extractor,
query, and exporter without breaking module encapsulation.
-/

namespace LeanGraphTest.ModulePublicApi

open Lean
open LeanGraph.Types
open LeanGraph.Unified
open LeanGraph.Origin
open LeanGraph.Query

private def check (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"[ModulePublicApiTest] FAILED: {msg}")

/-- Exercise every major public API from `LeanGraph` inside a `module` file. -/
public def verifyPublicApi (env : Environment) : IO Unit := do
  -- 1. EdgeType visual/label metadata must all be public
  check (EdgeType.extends.color == "blue") "EdgeType.extends.color"
  check (EdgeType.signatureType.style == "dashed") "EdgeType.signatureType.style"
  check (EdgeType.proofCall.penwidth == 3) "EdgeType.proofCall.penwidth"
  check (EdgeType.defCall.label == "def") "EdgeType.defCall.label"

  -- 2. Environment.moduleOf? and Unified.classifyDeclarationType
  let mod? := env.moduleOf? `LeanGraphTest.Fixtures.pubHelper
  check (mod? == some `LeanGraphTest.Fixtures) s!"Expected Fixtures module, got {mod?}"
  let dt := classifyDeclarationType env `LeanGraphTest.Fixtures.Point
  check (dt == .structure) s!"Expected .structure for Point, got {repr dt}"

  -- 3. Pure buildRawKernelGraph with RawGraphConfig
  let cfg : RawGraphConfig := {
    moduleFilter := some (· == `LeanGraphTest.Fixtures)
    withDocstrings := true
    withSigMeta := true
    withKernelAux := true
  }
  let g := buildRawKernelGraph env cfg
  check (g.nodes.contains `LeanGraphTest.Fixtures.pubHelper) "pubHelper in raw graph"

  -- 4. FilterCommon re-exported from LeanGraph
  check (Lean.Environment.shouldIncludeConstant env `LeanGraphTest.Fixtures.pubHelper false)
    "shouldIncludeConstant on pubHelper"

  -- 5. TypeDeps & ProofDeps public helpers
  if let some info := env.find? `LeanGraphTest.Fixtures.pubHelper then
    let _ := Lean.Environment.rawSigEdges info
    let _ := Lean.Environment.rawSigNames info
    let _ := Lean.Environment.valueDeps env `LeanGraphTest.Fixtures.pubHelper info
    let _ := Lean.Environment.valueDepsComplete env `LeanGraphTest.Fixtures.pubHelper info

  -- 6. Origin & Query APIs
  let origins := collectOrigins env g.nodes.toArray
  let _ := commandSiblings env origins g.nodes.toArray
  let _ := affectedModules env #[`LeanGraphTest.Fixtures]
  let rev := buildReverseIndex g
  let _ := bfs #[`LeanGraphTest.Fixtures.pubHelper] (fun n => rev[n]?.getD #[]) (some 2)
  let resolved := resolveUserName env `LeanGraphTest.Fixtures.privHelper
  check resolved.isSome "resolveUserName must resolve private Fixtures.privHelper"

  -- 7. Exporters re-exported from LeanGraph (type-check references)
  let _ : UnifiedGraph → System.FilePath → Option (Std.HashSet String) → IO Unit :=
    fun g p a => LeanGraph.Unified.Export.writeUnifiedGraphToFile g p a
  let _ : UnifiedGraph → System.FilePath → Option (Std.HashSet String) → IO Unit :=
    fun g p a => LeanGraph.Unified.Export.writeUnifiedGraphToNdjson g p a

  IO.println "✓ ModulePublicApiTest passed (pure `public import LeanGraph`, zero `import all`)"

end LeanGraphTest.ModulePublicApi
