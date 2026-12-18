/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/

import LeanGraph

/-!
# Snapshot Overlay, Stats & Per-Module Extraction Tests

Tests for:
- `IndexedSnapshot.withOverlayEdges`: deduplication against existing reverse
  edges and within the overlay, self-loop / unknown-name ignoring, CSR rebuild
  of malformed offsets, BFS reachability through overlay edges, preservation of
  kernel-edge BFS order, and `LGSN` v1 `toBytes`/`fromBytes` round-trips
- `IndexedSnapshot.stats` / `SnapshotStats`
- `buildModuleRawGraph` parity with `buildRawKernelGraph` +
  `moduleFilter := some (· == modName)` across several modules and configs
- Shared blacklist helpers `LeanGraph.Origin.isBlackListedDecl` / `isKernelAuxDecl`
-/

namespace LeanGraphTest.OverlayModule

open Lean
open LeanGraph.Types
open LeanGraph.Unified
open LeanGraph.Origin
open LeanGraph.Query
open LeanGraph.Snapshot

private def check (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"[OverlayModuleTests] FAILED: {msg}")

private def assertSnapEq (label : String) (a b : IndexedSnapshot) : IO Unit := do
  check (a.scopes == b.scopes) s!"{label}: scopes mismatch"
  check (a.modules == b.modules) s!"{label}: modules mismatch"
  check (a.moduleImports == b.moduleImports) s!"{label}: moduleImports mismatch"
  check (a.names == b.names) s!"{label}: names mismatch"
  check (a.nameToId.size == b.nameToId.size) s!"{label}: nameToId size mismatch"
  for i in [:a.names.size] do
    check (b.nameToId[a.names[i]!]? == some i.toUInt32) s!"{label}: nameToId[{a.names[i]!}] mismatch"
  check (a.nodeMod == b.nodeMod) s!"{label}: nodeMod mismatch"
  check (a.nodeFlags == b.nodeFlags) s!"{label}: nodeFlags mismatch"
  check (a.nodeRange == b.nodeRange) s!"{label}: nodeRange mismatch"
  check (a.revOffsets == b.revOffsets) s!"{label}: revOffsets {a.revOffsets} != {b.revOffsets}"
  check (a.revTargets == b.revTargets) s!"{label}: revTargets {a.revTargets} != {b.revTargets}"
  check (a.sibOffsets == b.sibOffsets) s!"{label}: sibOffsets mismatch"
  check (a.sibTargets == b.sibTargets) s!"{label}: sibTargets mismatch"

private def roundTrip (label : String) (snap : IndexedSnapshot) : IO IndexedSnapshot := do
  match IndexedSnapshot.fromBytes snap.toBytes with
  | .ok s =>
    assertSnapEq s!"{label} round-trip" snap s
    pure s
  | .error e => throw (IO.userError s!"[OverlayModuleTests] {label}: fromBytes failed: {e}")

private def mkNameToId (names : Array Name) : Std.HashMap Name UInt32 := Id.run do
  let mut m : Std.HashMap Name UInt32 := {}
  for i in [:names.size] do
    m := m.insert names[i]! i.toUInt32
  return m

/-! ### Synthetic overlay tests -/

/--
Synthetic 4-node snapshot `A B C D` with one kernel reverse edge `A → B`
(`B` uses `A`) and one sibling pair `C ↔ D`.
-/
private def synthSnapshot : IndexedSnapshot :=
  let names : Array Name := #[`Ov.A, `Ov.B, `Ov.C, `Ov.D]
  { scopes        := #[`Ov]
    modules       := #[`Ov.Mod]
    moduleImports := #[#[]]
    names
    nameToId      := mkNameToId names
    nodeMod       := #[0, 0, 0, noModule]
    nodeFlags     := #[flagUserWritten, flagUserWritten ||| flagPrivate, flagGenerated, flagPrivate]
    nodeRange     := #[some { startLine := 1, startCol := 0, endLine := 2, endCol := 5 }, none, none, none]
    revOffsets    := #[0, 1, 1, 1, 1]
    revTargets    := #[1]
    sibOffsets    := #[0, 0, 0, 1, 2]
    sibTargets    := #[3, 2] }

private def testSyntheticOverlay : IO Unit := do
  let base := synthSnapshot
  let _ ← roundTrip "synthetic base" base

  -- stats on the base snapshot
  let st := base.stats
  let expectedSt : SnapshotStats := {
    nodeCount := 4, moduleCount := 1, revEdgeCount := 1, sibEdgeCount := 2,
    userWrittenCount := 2, privateCount := 2 }
  check (st == expectedSt)
    s!"Unexpected base stats: {st}"
  check (!st.render.isEmpty && toString st == st.render) "SnapshotStats ToString must match render"

  -- BFS from A before overlay: A, B
  let bfsBefore := base.bfsReverseWithSiblings #[0]
  check (bfsBefore == #[(0, 0, none), (1, 1, some (0, false))])
    s!"Unexpected base BFS: {bfsBefore}"

  -- Overlay: duplicate of kernel edge, new edges, in-overlay duplicate,
  -- self-loop, and unknown names on either side.
  let overlay : Array (Name × Name) := #[
    (`Ov.A, `Ov.B),        -- duplicate of existing kernel edge (ignored)
    (`Ov.A, `Ov.C),        -- new: C uses A
    (`Ov.A, `Ov.C),        -- duplicate within overlay (ignored)
    (`Ov.C, `Ov.B),        -- new: B uses C
    (`Ov.B, `Ov.B),        -- self-loop (ignored)
    (`Ov.Unknown, `Ov.A),  -- unknown dep (ignored)
    (`Ov.A, `Ov.Unknown)   -- unknown src (ignored)
  ]
  let ov := base.withOverlayEdges overlay
  check (ov.revOffsets == #[0, 2, 2, 3, 3]) s!"Unexpected overlay revOffsets {ov.revOffsets}"
  check (ov.revTargets == #[1, 2, 1]) s!"Unexpected overlay revTargets {ov.revTargets}"
  check (ov.revNeighbors 0 == #[1, 2]) s!"revNeighbors A = {ov.revNeighbors 0}"
  check (ov.revNeighbors 2 == #[1]) s!"revNeighbors C = {ov.revNeighbors 2}"
  -- All non-reverse fields untouched; original snapshot unchanged (persistent).
  check (ov.names == base.names && ov.nodeFlags == base.nodeFlags &&
         ov.sibOffsets == base.sibOffsets && ov.sibTargets == base.sibTargets &&
         ov.nodeMod == base.nodeMod && ov.nodeRange == base.nodeRange &&
         ov.modules == base.modules && ov.scopes == base.scopes)
    "withOverlayEdges must only modify the reverse CSR"
  check (base.revOffsets == #[0, 1, 1, 1, 1] && base.revTargets == #[1])
    "withOverlayEdges must not mutate the input snapshot"
  check (ov.stats.revEdgeCount == 3) s!"Overlay revEdgeCount {ov.stats.revEdgeCount} != 3"

  -- BFS reachability through overlay edges: kernel edge A → B keeps its slot,
  -- overlay A → C follows, and D is reached from C via the sibling CSR.
  let bfsAfter := ov.bfsReverseWithSiblings #[0]
  check (bfsAfter == #[(0, 0, none), (1, 1, some (0, false)), (2, 1, some (0, false)),
                       (3, 2, some (2, true))])
    s!"Unexpected overlay BFS: {bfsAfter}"
  -- C now reaches B through the overlay edge C → B.
  let bfsC := ov.bfsReverseWithSiblings #[2]
  check (bfsC.any (fun (v, d, p) => v == 1 && d == 1 && p == some (2, false)))
    s!"Expected B reachable from C via overlay, got {bfsC}"

  -- Idempotence: re-applying the same overlay adds nothing.
  let ov2 := ov.withOverlayEdges overlay
  assertSnapEq "overlay idempotence" ov ov2

  -- Empty / all-ignored overlays return an identical snapshot.
  assertSnapEq "empty overlay" base (base.withOverlayEdges #[])
  assertSnapEq "ignored-only overlay"
    base (base.withOverlayEdges #[(`Ov.Nope, `Ov.A), (`Ov.A, `Ov.A), (`Ov.A, `Ov.B)])

  -- LGSN v1 binary round-trip of the overlaid snapshot (format unchanged).
  let ovBytes := ov.toBytes
  check (ovBytes.extract 0 4 == snapshotMagic) "Overlaid snapshot must keep LGSN magic"
  let ovRt ← roundTrip "synthetic overlay" ov
  check (ovRt.bfsReverseWithSiblings #[0] == bfsAfter) "BFS must survive overlay round-trip"
  check (ovRt.stats == ov.stats) "stats must survive overlay round-trip"

  -- Disk round-trip (save / load).
  let tmpPath : System.FilePath := "/tmp/leangraph-overlay-unit-test.bin"
  ov.save tmpPath
  let ovLoaded ← try
    IndexedSnapshot.load tmpPath
  finally
    try IO.FS.removeFile tmpPath catch _ => pure ()
  assertSnapEq "synthetic overlay save/load" ov ovLoaded

  -- Malformed reverse CSR (missing offsets) is rebuilt cleanly to `n + 1` offsets.
  let broken := { base with revOffsets := #[], revTargets := #[] }
  let fixed := broken.withOverlayEdges #[(`Ov.D, `Ov.A)]
  check (fixed.revOffsets == #[0, 0, 0, 0, 1] && fixed.revTargets == #[0])
    s!"Malformed CSR rebuild: offsets {fixed.revOffsets}, targets {fixed.revTargets}"
  let _ ← roundTrip "rebuilt malformed CSR" fixed

  -- Empty snapshot accepts (and ignores) overlays.
  let empty : IndexedSnapshot := {
    scopes := #[], modules := #[], moduleImports := #[], names := #[], nameToId := {},
    nodeMod := #[], nodeFlags := #[], nodeRange := #[],
    revOffsets := #[0], revTargets := #[], sibOffsets := #[0], sibTargets := #[] }
  assertSnapEq "empty snapshot overlay" empty (empty.withOverlayEdges #[(`Ov.A, `Ov.B)])
  let zeroSt : SnapshotStats := {
    nodeCount := 0, moduleCount := 0, revEdgeCount := 0, sibEdgeCount := 0,
    userWrittenCount := 0, privateCount := 0 }
  check (empty.stats == zeroSt)
    s!"Unexpected empty stats: {empty.stats}"

  IO.println "✓ Synthetic withOverlayEdges / stats tests passed"

/-! ### Environment-backed overlay tests on `LeanGraphTest.Fixtures` -/

private def testFixturesOverlay (env : Environment) : IO Unit := do
  let modName := `LeanGraphTest.Fixtures
  let g := buildModuleRawGraph env modName { withSigMeta := false, withKernelAux := true }
  let names := g.nodes.toArray
  let origins := collectOrigins env names
  let snap := IndexedSnapshot.build env g origins #[`LeanGraphTest]

  let pubHelper := `LeanGraphTest.Fixtures.pubHelper
  let pubThm := `LeanGraphTest.Fixtures.pubThm
  let parser := `LeanGraphTest.Fixtures.sampleParserDescr
  let some pubId := snap.nameToId[pubHelper]? | throw (IO.userError "pubHelper missing from snapshot")
  let some thmId := snap.nameToId[pubThm]? | throw (IO.userError "pubThm missing from snapshot")
  let some parserId := snap.nameToId[parser]? | throw (IO.userError "sampleParserDescr missing")

  -- Kernel edge pubHelper → pubThm exists (pubThm's signature mentions pubHelper).
  check ((snap.revNeighbors pubId).contains thmId) "Expected kernel reverse edge pubHelper → pubThm"

  -- Before overlay, pubHelper/pubThm are not reachable from sampleParserDescr.
  let before := snap.bfsReverseWithSiblings #[parserId]
  check (!before.any (·.1 == pubId)) s!"pubHelper unexpectedly reachable from parser: {before}"

  -- Overlay a source-only edge ("pubHelper's proof uses `simp [sampleParserDescr]`")
  -- plus a duplicate of the existing kernel edge.
  let ov := snap.withOverlayEdges #[(parser, pubHelper), (pubHelper, pubThm), (`No.Such.Decl, pubHelper)]
  check (ov.revTargets.size == snap.revTargets.size + 1)
    s!"Exactly one new reverse edge expected: {snap.revTargets.size} → {ov.revTargets.size}"
  check (ov.revOffsets.size == ov.names.size + 1) "Rebuilt revOffsets must have names.size + 1 entries"
  -- Every original reverse slice is a prefix of the rebuilt slice.
  for i in [:snap.names.size] do
    let oldN := snap.revNeighbors i.toUInt32
    let newN := ov.revNeighbors i.toUInt32
    check (newN.extract 0 oldN.size == oldN) s!"Kernel reverse edges of {snap.names[i]!} reordered"

  let after := ov.bfsReverseWithSiblings #[parserId]
  check (after.any (fun (v, d, p) => v == pubId && d == 1 && p == some (parserId, false)))
    s!"pubHelper must be reachable from parser at depth 1 via overlay, got {after}"
  check (after.any (fun (v, _, _) => v == thmId))
    "pubThm must be transitively reachable from parser through overlay + kernel edges"

  -- Kernel-only BFS from pubHelper is unchanged by an overlay rooted elsewhere.
  check (ov.bfsReverseWithSiblings #[pubId] == snap.bfsReverseWithSiblings #[pubId])
    "Overlay on parser must not change BFS from pubHelper"

  -- Binary round-trip of the overlaid environment snapshot.
  let ovRt ← roundTrip "Fixtures overlay" ov
  check (ovRt.bfsReverseWithSiblings #[parserId] == after) "Fixtures overlay BFS must survive round-trip"

  -- Stats sanity on a real snapshot.
  let st := ov.stats
  check (st.nodeCount == names.size) s!"stats.nodeCount {st.nodeCount} != {names.size}"
  check (st.moduleCount == ov.modules.size) "stats.moduleCount mismatch"
  check (st.revEdgeCount == ov.revTargets.size) "stats.revEdgeCount mismatch"
  check (st.sibEdgeCount == ov.sibTargets.size) "stats.sibEdgeCount mismatch"
  check (st.userWrittenCount > 0 && st.userWrittenCount ≤ st.nodeCount)
    s!"Expected some user-written nodes, got {st}"
  check (st.privateCount ≥ 2) s!"Expected ≥ 2 private nodes (privHelper, privThm), got {st}"
  let expectedPriv := names.foldl (fun acc n => if isPrivateName n then acc + 1 else acc) 0
  check (st.privateCount == expectedPriv) s!"stats.privateCount {st.privateCount} != {expectedPriv}"

  IO.println s!"✓ Fixtures withOverlayEdges tests passed ({st})"

/-! ### `buildModuleRawGraph` parity -/

private def nameMapEntries {α : Type} (m : NameMap α) : Array (Name × α) :=
  m.foldl (fun acc k v => acc.push (k, v)) #[]

private def assertGraphEq (label : String) (a b : UnifiedGraph) : IO Unit := do
  check (a.nodes.toArray == b.nodes.toArray)
    s!"{label}: nodes differ ({a.nodes.size} vs {b.nodes.size})"
  check (nameMapEntries a.nodeTypes == nameMapEntries b.nodeTypes) s!"{label}: nodeTypes differ"
  check (nameMapEntries a.nodeModules == nameMapEntries b.nodeModules) s!"{label}: nodeModules differ"
  check (nameMapEntries a.nodeDocstrings == nameMapEntries b.nodeDocstrings) s!"{label}: nodeDocstrings differ"
  check (a.nodeInstances.toArray == b.nodeInstances.toArray) s!"{label}: nodeInstances differ"
  check (a.nodeTacticObjects.toArray == b.nodeTacticObjects.toArray) s!"{label}: nodeTacticObjects differ"
  check (nameMapEntries a.signatureEdges == nameMapEntries b.signatureEdges) s!"{label}: signatureEdges differ"
  check (nameMapEntries a.proofEdges == nameMapEntries b.proofEdges) s!"{label}: proofEdges differ"
  check (nameMapEntries a.defEdges == nameMapEntries b.defEdges) s!"{label}: defEdges differ"
  check (nameMapEntries a.extendsEdges == nameMapEntries b.extendsEdges) s!"{label}: extendsEdges differ"
  check (nameMapEntries a.fieldEdges == nameMapEntries b.fieldEdges) s!"{label}: fieldEdges differ"
  check (nameMapEntries a.docRefEdges == nameMapEntries b.docRefEdges) s!"{label}: docRefEdges differ"

private def testModuleRawGraphParity (env : Environment) : IO Unit := do
  let mods : Array Name := #[
    `LeanGraphTest.Fixtures,
    `LeanGraphTest.ProofDepsTests,
    `LeanGraphTest.AnotherFileWithTransitiveImports,
    `LeanGraphTest.Used,
    `Init.Prelude
  ]
  let cfgs : Array (String × RawGraphConfig) := #[
    ("default", {}),
    ("full", { withDocstrings := true, withSigMeta := true, withKernelAux := true }),
    ("fast", { withDocstrings := false, withSigMeta := false, withKernelAux := true })
  ]
  let mut checked : Nat := 0
  for modName in mods do
    check (env.header.moduleNames.contains modName) s!"Test module {modName} not imported"
    for (cfgLabel, cfg) in cfgs do
      let expected := buildRawKernelGraph env { cfg with moduleFilter := some (· == modName) }
      let actual := buildModuleRawGraph env modName cfg
      assertGraphEq s!"buildModuleRawGraph({modName}, {cfgLabel})" expected actual
      for n in actual.nodes do
        check (actual.nodeModules.find? n == some modName)
          s!"buildModuleRawGraph({modName}): node {n} has module {actual.nodeModules.find? n}"
      checked := checked + 1

  -- Fixtures must be non-empty and include private declarations from `.olean.private`.
  let gFix := buildModuleRawGraph env `LeanGraphTest.Fixtures
  check (gFix.nodes.contains `LeanGraphTest.Fixtures.pubHelper) "Module graph must contain pubHelper"
  let some privName := resolveUserName env `LeanGraphTest.Fixtures.privHelper (some `LeanGraphTest.Fixtures)
    | throw (IO.userError "privHelper not resolvable")
  check (gFix.nodes.contains privName) s!"Module graph must contain private {privName}"

  -- A caller-supplied `moduleFilter` is overridden by the module scope.
  let gOverride := buildModuleRawGraph env `LeanGraphTest.Fixtures { moduleFilter := some (fun _ => true) }
  assertGraphEq "moduleFilter override" gFix gOverride

  -- Unknown module: empty graph, same as the filtered full fold.
  let gUnknown := buildModuleRawGraph env `LeanGraphTest.DoesNotExist
  check gUnknown.nodes.isEmpty s!"Unknown module must yield an empty graph, got {gUnknown.nodes.size} nodes"
  assertGraphEq "unknown module"
    (buildRawKernelGraph env { moduleFilter := some (· == `LeanGraphTest.DoesNotExist) }) gUnknown

  IO.println s!"✓ buildModuleRawGraph parity passed ({checked} module × config combinations)"

/-! ### Shared blacklist helpers -/

private def testSharedBlacklist (env : Environment) : IO Unit := do
  -- Kernel auxiliaries are blacklisted.
  check (isKernelAuxDecl env `LeanGraphTest.Fixtures.Tree.rec) "Tree.rec must be a kernel aux decl"
  if env.contains `LeanGraphTest.Fixtures.Tree.casesOn then
    check (isKernelAuxDecl env `LeanGraphTest.Fixtures.Tree.casesOn) "Tree.casesOn must be a kernel aux decl"
  if env.contains `LeanGraphTest.Fixtures.Tree.noConfusion then
    check (isKernelAuxDecl env `LeanGraphTest.Fixtures.Tree.noConfusion) "Tree.noConfusion must be a kernel aux decl"
  check (isBlackListedDecl env `LeanGraphTest.Fixtures.Tree.rec) "Tree.rec must be blacklisted"
  -- User declarations (public and private) are not.
  check (!isKernelAuxDecl env `LeanGraphTest.Fixtures.Tree) "Tree must not be a kernel aux decl"
  check (!isBlackListedDecl env `LeanGraphTest.Fixtures.pubHelper) "pubHelper must not be blacklisted"
  let some privName := resolveUserName env `LeanGraphTest.Fixtures.privHelper (some `LeanGraphTest.Fixtures)
    | throw (IO.userError "privHelper not resolvable")
  check (!isBlackListedDecl env privName)
    s!"Private user declaration {privName} must not be blacklisted (private-aware isInternalDetail)"
  -- `shouldIncludeConstant` agrees with the shared blacklist on these cases.
  check (!Lean.Environment.shouldIncludeConstant env `LeanGraphTest.Fixtures.Tree.rec)
    "shouldIncludeConstant must exclude Tree.rec"
  check (Lean.Environment.shouldIncludeConstant env privName)
    "shouldIncludeConstant must include private privHelper"
  IO.println "✓ Shared blacklist helper tests passed"

/-- Run all overlay, stats, per-module extraction, and shared-blacklist tests. -/
def runOverlayModuleTests (env : Environment) : IO Unit := do
  testSyntheticOverlay
  testFixturesOverlay env
  testModuleRawGraphParity env
  testSharedBlacklist env
  IO.println "✓ OverlayModuleTests passed"

end LeanGraphTest.OverlayModule
