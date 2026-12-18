/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/

import Lean.Environment
import LeanGraphTest.ModulePublicApiTest
import LeanGraphTest.ProofDepsTests
import LeanGraphTest.UnifiedGraphTests
import LeanGraphTest.FilteringTests
import LeanGraphTest.RegressionTests
import LeanGraphTest.OverlayModuleTests
import LeanGraphTest.PerfAndQueryTests
import LeanGraphTest.ExportAndGraphTests

/-!
# Test Executable

Entry point for the LeanGraph test suite. Run with: `lake test` or `lake exe test`.
-/

open Lean

def main : IO UInt32 := do
  IO.println "════════════════════════════════════════"
  IO.println "  LeanGraph Test Suite"
  IO.println "════════════════════════════════════════"

  initSearchPath (← findSysroot)
  unsafe Lean.enableInitializersExecution
  let modules : Array Name := #[
    `LeanGraphTest.Fixtures,
    `LeanGraphTest.ProofDepsTests,
    `LeanGraphTest.AnotherFileWithTransitiveImports
  ]
  let env ← importModules (modules.map ({ module := · })) {}
    (trustLevel := 1024) (loadExts := true) (level := .private)

  let mut failures : Nat := 0
  let runSuite (label : String) (action : IO Unit) : IO Nat := do
    try
      action
      return 0
    catch e =>
      IO.eprintln s!"✗ {label} FAILED: {e}"
      return 1

  failures := failures + (← runSuite "ModulePublicApiTest" (LeanGraphTest.ModulePublicApi.verifyPublicApi env))
  failures := failures + (← runSuite "ProofDepsTests" (LeanGraphTest.ProofDeps.runProofDepsTests env))
  failures := failures + (← runSuite "UnifiedGraphTests" (LeanGraphTest.runUnifiedGraphTests env))
  failures := failures + (← runSuite "FilteringTests" (LeanGraphTest.runFilteringTests env))
  failures := failures + (← runSuite "OverlayModuleTests" (LeanGraphTest.OverlayModule.runOverlayModuleTests env))
  failures := failures + (← runSuite "PerfAndQueryTests" (LeanGraphTest.PerfAndQuery.runPerfAndQueryTests env))
  failures := failures + (← runSuite "ExportAndGraphTests" (LeanGraphTest.ExportAndGraph.runExportAndGraphTests env))
  failures := failures + (← runSuite "RegressionTests.testFilteringAPIs" (do
    let _ ← LeanGraphTest.testFilteringAPIs.toIO
      { fileName := "<test>", fileMap := default } { env }))

  IO.println "════════════════════════════════════════"
  if failures == 0 then
    IO.println "  ✅ All LeanGraph tests passed!"
    IO.println "════════════════════════════════════════"
    return 0
  else
    IO.eprintln s!"  ❌ {failures} test suite(s) failed"
    IO.println "════════════════════════════════════════"
    return 1
