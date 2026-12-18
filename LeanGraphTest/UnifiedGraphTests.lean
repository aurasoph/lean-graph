/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/

import LeanGraph

/-!
# Unified Graph & TypeDeps Tests

Tests for:
- `TypeDeps.collectDeps` memoization on a deeply DAG-shared `Expr` ($2^{60}$ paths)
- `SigEdgeMeta` extraction (`position`, `binderKind`, `appRole`, `viaProj`) and `rawSigNames`
- `buildRawKernelGraph` with `moduleFilter`, `withSigMeta`, `withKernelAux`, `withDocstrings`
- `rawUnifiedGraphWith` in `CoreM`
- `module` + `private` declarations loaded via `importModules (level := .private)`
- `classifyDeclarationType` and `Environment.moduleOf?`
- Structural `nodeTacticObjects` tagging
-/

namespace LeanGraphTest

open Lean
open LeanGraph.Types
open LeanGraph.Unified
open LeanGraph.Query

private def check (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"[UnifiedGraphTests] FAILED: {msg}")

/-- Test `TypeDeps.collectDeps` memoization on a depth-60 binary DAG ($2^{60}$ paths). -/
private def testTypeDepsMemoization : IO Unit := do
  -- Build a deeply shared binary DAG: e_0 = Nat.zero, e_{k+1} = Nat.add e_k e_k
  -- Without (Expr, UInt8) memoization this walks 2^60 subtrees and hangs forever.
  let f := mkConst ``Nat.add
  let mut dag := mkConst ``Nat.zero
  for _ in [:60] do
    dag := mkApp (mkApp f dag) dag
  let t0 ← IO.monoMsNow
  let edges := Lean.Environment.rawSigEdgesExpr dag
  let elapsed := (← IO.monoMsNow) - t0
  check (elapsed < 5000) s!"DAG memoization too slow: {elapsed}ms"
  let map : NameMap SigEdgeMeta := edges.foldl (fun m (n, em) => m.insert n em) {}
  check (map.contains ``Nat.add && map.contains ``Nat.zero)
    s!"Missing expected constants from DAG expr: {edges.map Prod.fst}"
  check ((map.find? ``Nat.add).map (·.appRole) == some .fn)
    s!"Expected Nat.add in fn role, got {repr (map.find? ``Nat.add)}"
  check ((map.find? ``Nat.zero).map (·.appRole) == some .arg)
    s!"Expected Nat.zero in arg role, got {repr (map.find? ``Nat.zero)}"

  -- Test forallE binder metadata + projection viaProj
  let sigExpr :=
    Expr.forallE `x (mkConst ``Nat)
      (Expr.forallE `h (mkConst ``Bool)
        (Expr.app (mkConst ``Eq) (Expr.proj ``Prod 0 (mkConst ``Prod.mk)))
        .instImplicit)
      .implicit
  let sigMap : NameMap SigEdgeMeta :=
    (Lean.Environment.rawSigEdgesExpr sigExpr).foldl (fun m (n, em) => m.insert n em) {}
  check (sigMap.find? ``Nat == some { position := .hyp, binderKind := .implicit, appRole := .arg, viaProj := false })
    s!"Unexpected Nat meta: {repr (sigMap.find? ``Nat)}"
  check (sigMap.find? ``Bool == some { position := .hyp, binderKind := .instImplicit, appRole := .arg, viaProj := false })
    s!"Unexpected Bool meta: {repr (sigMap.find? ``Bool)}"
  check ((sigMap.find? ``Eq).map (fun m => (m.position, m.appRole)) == some (.conclusion, .fn))
    s!"Unexpected Eq meta: {repr (sigMap.find? ``Eq)}"
  check ((sigMap.find? ``Prod).map (·.viaProj) == some true)
    s!"Expected Prod.viaProj == true, got {repr (sigMap.find? ``Prod)}"
  check ((sigMap.find? ``Prod.mk).map (·.viaProj) == some true)
    s!"Expected Prod.mk.viaProj == true, got {repr (sigMap.find? ``Prod.mk)}"

  IO.println s!"✓ TypeDeps DAG memoization (depth 60, 2^60 paths) finished in {elapsed}ms"

/-- Run all unified graph and raw kernel graph builder assertions. -/
def runUnifiedGraphTests (env : Environment) : IO Unit := do
  testTypeDepsMemoization

  let modName := `LeanGraphTest.Fixtures
  let g := buildRawKernelGraph env {
    moduleFilter := some (· == modName)
    withDocstrings := true
    withSigMeta := true
    withKernelAux := false
  }

  -- Every node in scoped graph belongs strictly to LeanGraphTest.Fixtures
  check (!g.nodes.isEmpty) "Scoped raw graph for Fixtures must be non-empty"
  for n in g.nodes do
    check (g.nodeModules.find? n == some modName)
      s!"Out-of-scope node {n} with module {g.nodeModules.find? n}"

  -- Public declarations present
  check (g.nodes.contains `LeanGraphTest.Fixtures.pubHelper) "Missing pubHelper"
  check (g.nodes.contains `LeanGraphTest.Fixtures.pubThm) "Missing pubThm"
  check (g.nodes.contains `LeanGraphTest.Fixtures.Point) "Missing Point"
  check (g.nodes.contains `LeanGraphTest.Fixtures.HasWeight) "Missing HasWeight"
  check (g.nodes.contains `LeanGraphTest.Fixtures.instHasWeightPoint) "Missing instHasWeightPoint"

  -- Private declarations from compiled `module` file present (requires level := .private)
  let some privHelperName := resolveUserName env `LeanGraphTest.Fixtures.privHelper (some modName)
    | throw (IO.userError "privHelper not loaded from .olean.private!")
  let some privThmName := resolveUserName env `LeanGraphTest.Fixtures.privThm (some modName)
    | throw (IO.userError "privThm not loaded from .olean.private!")
  check (isPrivateName privHelperName) s!"Expected private name for privHelper, got {privHelperName}"
  check (g.nodes.contains privHelperName) s!"Private helper {privHelperName} missing from raw graph"
  check (g.nodes.contains privThmName) s!"Private theorem {privThmName} missing from raw graph"

  -- Proof/def edges across public/private boundary
  let pubThmSig := sigDepsOf g `LeanGraphTest.Fixtures.pubThm
  check (pubThmSig.contains `LeanGraphTest.Fixtures.pubHelper)
    s!"Expected pubThm signature to reference pubHelper, got {pubThmSig}"
  let privThmSig := sigDepsOf g privThmName
  check (privThmSig.contains privHelperName && privThmSig.contains `LeanGraphTest.Fixtures.pubHelper)
    s!"Expected privThm signature to reference privHelper and pubHelper, got {privThmSig}"
  let privHelperDefs := (g.defEdges.find? privHelperName).getD #[]
  check (privHelperDefs.contains `LeanGraphTest.Fixtures.pubHelper)
    s!"Expected privHelper defEdges to reference pubHelper, got {privHelperDefs}"

  -- Declaration type classification
  check (classifyDeclarationType env `LeanGraphTest.Fixtures.Point == .structure) "Point -> .structure"
  check (classifyDeclarationType env `LeanGraphTest.Fixtures.HasWeight == .class) "HasWeight -> .class"
  check (classifyDeclarationType env `LeanGraphTest.Fixtures.instHasWeightPoint == .instance) "inst -> .instance"
  check (classifyDeclarationType env `LeanGraphTest.Fixtures.pubThm == .theorem) "pubThm -> .theorem"
  check (classifyDeclarationType env `LeanGraphTest.Fixtures.pubHelper == .definition) "pubHelper -> .definition"
  check (classifyDeclarationType env `LeanGraphTest.Fixtures.Tree == .inductive) "Tree -> .inductive"
  check (classifyDeclarationType env `LeanGraphTest.Fixtures.Tree.leaf == .constructor) "Tree.leaf -> .constructor"
  check (classifyDeclarationType env `LeanGraphTest.Fixtures.Tree.rec == .recursor) "Tree.rec -> .recursor"

  -- Instance & tactic-object metadata
  check (g.nodeInstances.contains `LeanGraphTest.Fixtures.instHasWeightPoint)
    "instHasWeightPoint must be in nodeInstances"
  check (!g.nodeInstances.contains `LeanGraphTest.Fixtures.pubHelper)
    "pubHelper must not be in nodeInstances"
  check (g.nodeTacticObjects.contains `LeanGraphTest.Fixtures.sampleMetaFn)
    "sampleMetaFn (MetaM) must be tagged in nodeTacticObjects"
  check (g.nodeTacticObjects.contains `LeanGraphTest.Fixtures.sampleParserDescr)
    "sampleParserDescr (ParserDescr) must be tagged in nodeTacticObjects"
  check (!g.nodeTacticObjects.contains `LeanGraphTest.Fixtures.pubHelper)
    "pubHelper must not be tagged in nodeTacticObjects"
  check (!g.nodeTacticObjects.contains `LeanGraphTest.Fixtures.pubThm)
    "pubThm must not be tagged in nodeTacticObjects"

  -- Docstrings populated when withDocstrings := true
  check ((g.nodeDocstrings.find? `LeanGraphTest.Fixtures.pubHelper).isSome)
    "Expected docstring for pubHelper when withDocstrings := true"

  -- withSigMeta := false uses rawSigNames and matches target set
  let gFast := buildRawKernelGraph env {
    moduleFilter := some (· == modName)
    withDocstrings := false
    withSigMeta := false
    withKernelAux := true
  }
  check (gFast.nodeDocstrings.isEmpty) "withDocstrings := false should skip docstrings"
  let fastPubThmSig := sigDepsOf gFast `LeanGraphTest.Fixtures.pubThm
  for dep in pubThmSig do
    check (fastPubThmSig.contains dep) s!"Missing sig dep {dep} in withSigMeta := false graph"
  let treeAuxDeps := (gFast.defEdges.find? `LeanGraphTest.Fixtures.Tree).getD #[]
  check (treeAuxDeps.contains `LeanGraphTest.Fixtures.Tree.leaf &&
          treeAuxDeps.contains `LeanGraphTest.Fixtures.Tree.node)
    s!"withKernelAux := true must include Tree ctors, got {treeAuxDeps}"

  -- rawUnifiedGraphWith in CoreM produces consistent scoped graph
  let (gCore, _) ← (rawUnifiedGraphWith env {
    moduleFilter := some (· == modName)
    withDocstrings := true
    verbose := false
  }).toIO { fileName := "<test>", fileMap := default } { env }
  check (gCore.nodes.size == g.nodes.size)
    s!"rawUnifiedGraphWith node count ({gCore.nodes.size}) != buildRawKernelGraph ({g.nodes.size})"
  check (gCore.nodeTacticObjects.contains `LeanGraphTest.Fixtures.sampleMetaFn)
    "rawUnifiedGraphWith must tag tactic objects"

  IO.println s!"✓ UnifiedGraphTests passed ({g.nodes.size} scoped nodes verified)"

end LeanGraphTest
