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
open LeanGraph.Snapshot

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

  -- 7. Binary Snapshot API (usable via pure `public import LeanGraph`)
  let snap := IndexedSnapshot.build env g origins #[`LeanGraphTest]
  let bytes := snap.toBytes
  match IndexedSnapshot.fromBytes bytes with
  | .error err => throw (IO.userError s!"[ModulePublicApiTest] IndexedSnapshot.fromBytes failed: {err}")
  | .ok snap' =>
    check (snap'.names == snap.names) "Snapshot round-trip names"
    let privIds := snap'.resolveUserName `LeanGraphTest.Fixtures.privHelper (some `LeanGraphTest.Fixtures)
    check (!privIds.isEmpty) "Snapshot.resolveUserName must resolve Fixtures.privHelper"
    let bfsRes := snap'.bfsReverseWithSiblings privIds
    check (!bfsRes.isEmpty) "Snapshot.bfsReverseWithSiblings must be non-empty"
    if let some modIdx := snap'.moduleIdxOf? `LeanGraphTest.Fixtures then
      let aff := snap'.affectedModules #[modIdx]
      check (aff.contains `LeanGraphTest.Fixtures) "Snapshot.affectedModules must include Fixtures"
  let _ : IndexedSnapshot → System.FilePath → IO Unit := IndexedSnapshot.save
  let _ : System.FilePath → IO IndexedSnapshot := IndexedSnapshot.load
  let _ : UInt32 := noModule

  -- 7b. P2 APIs: per-module extraction, overlay edges, stats, shared blacklist
  let gMod := buildModuleRawGraph env `LeanGraphTest.Fixtures { withSigMeta := false }
  check (gMod.nodes.size == (buildRawKernelGraph env
      { withSigMeta := false, moduleFilter := some (· == `LeanGraphTest.Fixtures) }).nodes.size)
    "buildModuleRawGraph node count must match moduleFilter-scoped buildRawKernelGraph"
  let snapStats : SnapshotStats := snap.stats
  check (snapStats.nodeCount == snap.names.size) "IndexedSnapshot.stats.nodeCount"
  let _ : String := snapStats.render
  let _ : String := toString snapStats
  let overlaid := snap.withOverlayEdges
    #[(`LeanGraphTest.Fixtures.sampleParserDescr, `LeanGraphTest.Fixtures.pubHelper)]
  check (overlaid.revTargets.size == snap.revTargets.size + 1)
    "IndexedSnapshot.withOverlayEdges must add exactly one new reverse edge"
  match IndexedSnapshot.fromBytes overlaid.toBytes with
  | .error err => throw (IO.userError s!"[ModulePublicApiTest] overlay round-trip failed: {err}")
  | .ok rt => check (rt.revTargets == overlaid.revTargets) "Overlay snapshot LGSN round-trip"
  check (isKernelAuxDecl env `LeanGraphTest.Fixtures.Tree.rec) "Origin.isKernelAuxDecl on Tree.rec"
  check (!isBlackListedDecl env `LeanGraphTest.Fixtures.pubHelper) "Origin.isBlackListedDecl on pubHelper"
  let _ : Lean.DeclarationRanges → DeclRange := DeclRange.ofRanges

  -- 7c. P3 APIs: buildWith, fingerprint, plan validation, tagged BFS
  let snapWith := IndexedSnapshot.buildWith env g origins #[`LeanGraphTest]
    (buildReverseIndex g (includeOverlays := false)) (commandSiblings env origins g.nodes.toArray)
  check (snapWith.toBytes == snap.toBytes) "IndexedSnapshot.buildWith must match build byte-for-byte"
  let fp : UInt64 := IndexedSnapshot.moduleFingerprint snap
  check (fp == snapWith.moduleFingerprint) "IndexedSnapshot.moduleFingerprint must be deterministic"
  let _ : ByteArray → UInt64 := fnv1a64
  match snap.validateForPlan #[`LeanGraphTest] #[`LeanGraphTest.Fixtures] with
  | .error err => throw (IO.userError s!"[ModulePublicApiTest] validateForPlan rejected a valid plan: {err}")
  | .ok () => pure ()
  match IndexedSnapshot.validateForPlan snap #[`Other] #[] with
  | .error _ => pure ()
  | .ok () => throw (IO.userError "[ModulePublicApiTest] validateForPlan accepted mismatched scopes")
  let revNext : Name → Array Name := fun n => rev[n]?.getD #[]
  let tagged := LeanGraph.Query.bfsTagged #[`LeanGraphTest.Fixtures.pubHelper] revNext (fun _ => #[]) (some 2)
  let plain := bfs #[`LeanGraphTest.Fixtures.pubHelper] revNext (some 2)
  check (tagged.map (fun (v, d, p?) => (v, d, p?.map Prod.fst)) == plain)
    "Query.bfsTagged with empty secondary must match Query.bfs"
  check (tagged.all (fun (_, _, p?) => p?.all (fun (_, isSecondary) => !isSecondary)))
    "Query.bfsTagged with empty secondary must tag every edge as primary"

  -- 8. Exporters re-exported from LeanGraph (type-check references)
  let _ : UnifiedGraph → System.FilePath → Option (Std.HashSet String) → IO Unit :=
    fun g p a => LeanGraph.Unified.Export.writeUnifiedGraphToFile g p a
  let _ : UnifiedGraph → System.FilePath → Option (Std.HashSet String) → IO Unit :=
    fun g p a => LeanGraph.Unified.Export.writeUnifiedGraphToNdjson g p a

  IO.println "✓ ModulePublicApiTest passed (pure `public import LeanGraph`, zero `import all`)"

end LeanGraphTest.ModulePublicApi
