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
open LeanGraph.Origin
open LeanGraph.Query
open LeanGraph.Snapshot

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

private def assertSnapshotEq (label : String) (a b : IndexedSnapshot) : IO Unit := do
  check (a.scopes == b.scopes) s!"{label}: scopes mismatch"
  check (a.modules == b.modules) s!"{label}: modules mismatch"
  check (a.moduleImports == b.moduleImports) s!"{label}: moduleImports mismatch"
  check (a.names == b.names) s!"{label}: names mismatch"
  check (a.nameToId.size == b.nameToId.size) s!"{label}: nameToId size mismatch"
  for i in [:a.names.size] do
    let name := a.names[i]!
    check (b.nameToId[name]? == some i.toUInt32) s!"{label}: nameToId[{name}] mismatch"
  check (a.nodeMod == b.nodeMod) s!"{label}: nodeMod mismatch"
  check (a.nodeFlags == b.nodeFlags) s!"{label}: nodeFlags mismatch"
  check (a.nodeRange == b.nodeRange) s!"{label}: nodeRange mismatch"
  check (a.revOffsets == b.revOffsets) s!"{label}: revOffsets mismatch"
  check (a.revTargets == b.revTargets) s!"{label}: revTargets mismatch"
  check (a.sibOffsets == b.sibOffsets) s!"{label}: sibOffsets mismatch"
  check (a.sibTargets == b.sibTargets) s!"{label}: sibTargets mismatch"

private def expectSnapshotError (label : String) (bytes : ByteArray) : IO Unit := do
  match IndexedSnapshot.fromBytes bytes with
  | .error _ => pure ()
  | .ok _    => throw (IO.userError s!"[UnifiedGraphTests] FAILED: expected fromBytes error for {label}")

private def testSnapshotCorruptInputs (smallValid : ByteArray) : IO Unit := do
  -- Empty and short header inputs
  expectSnapshotError "empty ByteArray" ByteArray.empty
  expectSnapshotError "3-byte truncated magic" (ByteArray.mk #[0x4C, 0x47, 0x53])
  -- Bad magic
  expectSnapshotError "bad magic" (ByteArray.mk #[0x58, 0x58, 0x58, 0x58, 1, 0, 0, 0])
  -- Unsupported versions
  expectSnapshotError "version 0" (ByteArray.mk #[0x4C, 0x47, 0x53, 0x4E, 0, 0, 0, 0])
  expectSnapshotError "version 2" (ByteArray.mk #[0x4C, 0x47, 0x53, 0x4E, 2, 0, 0, 0])
  -- Every single truncated prefix of a valid snapshot must return .error cleanly
  for cut in [:smallValid.size] do
    expectSnapshotError s!"truncated prefix len={cut}" (smallValid.extract 0 cut)
  -- Extra trailing byte
  expectSnapshotError "extra trailing byte" (smallValid.push 0x00)
  -- Huge bogus nameCount (must reject before allocating)
  expectSnapshotError "bogus 0xFFFFFFFF nameCount"
    (ByteArray.mk #[0x4C, 0x47, 0x53, 0x4E, 1, 0, 0, 0, 0xFF, 0xFF, 0xFF, 0xFF])
  -- Invalid Name tag (tag = 9)
  expectSnapshotError "invalid Name tag"
    (ByteArray.mk #[0x4C, 0x47, 0x53, 0x4E, 1, 0, 0, 0, 1, 0, 0, 0, 9])
  -- Cyclic/forward parentId in Name table (entry 0 with tag=1, parentId=0)
  expectSnapshotError "forward parentId in Name table"
    (ByteArray.mk #[0x4C, 0x47, 0x53, 0x4E, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0])
  -- Invalid UTF-8 in Name string (entry 0 = anon, entry 1 = str(0, len=2, [0xFF, 0xFE]))
  expectSnapshotError "invalid UTF-8 in Name string"
    (ByteArray.mk #[
      0x4C, 0x47, 0x53, 0x4E, 1, 0, 0, 0,
      2, 0, 0, 0,
      0,
      1, 0, 0, 0, 0, 2, 0, 0, 0, 0xFF, 0xFE
    ])
  -- Out-of-bounds scope nameId
  expectSnapshotError "out-of-bounds scope nameId"
    (ByteArray.mk #[
      0x4C, 0x47, 0x53, 0x4E, 1, 0, 0, 0,
      1, 0, 0, 0, 0,           -- nameCount=1: [anonymous]
      1, 0, 0, 0, 5, 0, 0, 0   -- scopeCount=1: nameId=5 (oob)
    ])
  -- Corrupt CSR: non-zero initial offset (0 nodes, revTargetCount=0, revOffsets=[1])
  expectSnapshotError "corrupt CSR non-zero initial offset"
    (ByteArray.mk #[
      0x4C, 0x47, 0x53, 0x4E, 1, 0, 0, 0,
      0, 0, 0, 0,              -- nameCount=0
      0, 0, 0, 0,              -- scopeCount=0
      0, 0, 0, 0,              -- modCount=0
      0, 0, 0, 0,              -- nodeCount=0
      0, 0, 0, 0,              -- revTargetCount=0
      1, 0, 0, 0,              -- revOffsets[0]=1 (invalid!)
      0, 0, 0, 0,              -- sibTargetCount=0
      0, 0, 0, 0               -- sibOffsets[0]=0
    ])
  -- Invalid hasRange byte (2) on a 1-node snapshot
  expectSnapshotError "invalid hasRange byte"
    (ByteArray.mk #[
      0x4C, 0x47, 0x53, 0x4E, 1, 0, 0, 0,
      1, 0, 0, 0, 0,                    -- nameCount=1: [anonymous]
      0, 0, 0, 0,                       -- scopeCount=0
      0, 0, 0, 0,                       -- modCount=0
      1, 0, 0, 0,                       -- nodeCount=1
      0, 0, 0, 0,                       -- nameId=0
      0xFF, 0xFF, 0xFF, 0xFF,           -- modIdx=noModule
      0, 0,                             -- flags=0
      2                                 -- hasRange=2 (invalid!)
    ])
  -- Out-of-bounds node module index
  expectSnapshotError "out-of-bounds node module index"
    (ByteArray.mk #[
      0x4C, 0x47, 0x53, 0x4E, 1, 0, 0, 0,
      1, 0, 0, 0, 0,                    -- nameCount=1: [anonymous]
      0, 0, 0, 0,                       -- scopeCount=0
      0, 0, 0, 0,                       -- modCount=0
      1, 0, 0, 0,                       -- nodeCount=1
      0, 0, 0, 0,                       -- nameId=0
      0, 0, 0, 0,                       -- modIdx=0 (oob since modCount=0)
      0, 0,                             -- flags=0
      0                                 -- hasRange=0
    ])

private def testSnapshotSuite (env : Environment) (gFixtures : UnifiedGraph) : IO Unit := do
  let modName := `LeanGraphTest.Fixtures
  let origins := collectOrigins env gFixtures.nodes.toArray
  let scopes : Array Name := #[`LeanGraphTest]
  let snapBuilt := IndexedSnapshot.build env gFixtures origins scopes

  -- 1. Binary format header + exact round-trip (toBytes / fromBytes)
  let bytes := snapBuilt.toBytes
  check (bytes.size >= 8) "Serialized snapshot must have at least 8 bytes"
  check (bytes.extract 0 4 == snapshotMagic) "Snapshot magic must be LGSN"
  let snap ← match IndexedSnapshot.fromBytes bytes with
    | .ok s    => pure s
    | .error e => throw (IO.userError s!"[UnifiedGraphTests] fromBytes failed: {e}")
  assertSnapshotEq "Fixtures round-trip" snapBuilt snap

  -- 2. Disk persistence round-trip (save / load)
  let tmpPath : System.FilePath := "/tmp/leangraph-snapshot-unit-test.lgsn"
  snapBuilt.save tmpPath
  let snapLoaded ← try
    IndexedSnapshot.load tmpPath
  finally
    try IO.FS.removeFile tmpPath catch _ => pure ()
  assertSnapshotEq "Fixtures save/load" snapBuilt snapLoaded

  -- 3. Synthetic snapshot round-trip (empty + unicode + numeric Name + noModule + guillemet resolution)
  let emptySnap : IndexedSnapshot := {
    scopes := #[]
    modules := #[]
    moduleImports := #[]
    names := #[]
    nameToId := {}
    nodeMod := #[]
    nodeFlags := #[]
    nodeRange := #[]
    revOffsets := #[0]
    revTargets := #[]
    sibOffsets := #[0]
    sibTargets := #[]
  }
  let emptyBytes := emptySnap.toBytes
  match IndexedSnapshot.fromBytes emptyBytes with
  | .error e => throw (IO.userError s!"Empty snapshot round-trip failed: {e}")
  | .ok emptyRt => assertSnapshotEq "Empty snapshot" emptySnap emptyRt

  let numName := Name.num (Name.str .anonymous "NumNS") 123456789012345
  let unicodeName := Name.str (Name.str .anonymous "IdealFilter") "term_•_"
  let synthSnap : IndexedSnapshot := {
    scopes := #[`IdealFilter]
    modules := #[`IdealFilter.Base, `IdealFilter.Derived]
    moduleImports := #[#[], #[0]]
    names := #[.anonymous, numName, unicodeName]
    nameToId := (({} : Std.HashMap Name UInt32).insert .anonymous 0).insert numName 1 |>.insert unicodeName 2
    nodeMod := #[noModule, 0, 1]
    nodeFlags := #[0, flagGenerated, flagUserWritten]
    nodeRange := #[none, some { startLine := 10, startCol := 2, endLine := 15, endCol := 8 }, none]
    revOffsets := #[0, 0, 1, 1]
    revTargets := #[2]
    sibOffsets := #[0, 0, 0, 0]
    sibTargets := #[]
  }
  let synthBytes := synthSnap.toBytes
  match IndexedSnapshot.fromBytes synthBytes with
  | .error e => throw (IO.userError s!"Synthetic snapshot round-trip failed: {e}")
  | .ok synthRt =>
    assertSnapshotEq "Synthetic snapshot" synthSnap synthRt
    -- Guillemet-quoted resolution: IdealFilter.«term_•_» -> IdealFilter.term_•_
    let quoted := Name.str (Name.str .anonymous "IdealFilter") "«term_•_»"
    check (synthRt.resolveUserName quoted == #[2])
      s!"Expected guillemet fallback to resolve to #[2], got {synthRt.resolveUserName quoted}"

  -- 4. bfsReverseWithSiblings matches Query.bfs on LeanGraphTest.Fixtures
  let rev := buildReverseIndex gFixtures (includeOverlays := false)
  let sib := commandSiblings env origins gFixtures.nodes.toArray
  let seedGroups : Array (String × Array Name) := #[
    ("pubHelper", #[`LeanGraphTest.Fixtures.pubHelper]),
    ("withWhere", #[`LeanGraphTest.Fixtures.withWhere]),
    ("Point", #[`LeanGraphTest.Fixtures.Point]),
    ("multi-seed", #[`LeanGraphTest.Fixtures.pubHelper, `LeanGraphTest.Fixtures.withWhere])
  ]
  let mut sawUseEdge := false
  let mut sawSibEdge := false
  for (label, seedNames) in seedGroups do
    let seedIds := seedNames.filterMap (snap.nameToId[·]?)
    check (seedIds.size == seedNames.size) s!"All seeds for '{label}' must exist in snapshot"
    let expected := bfs seedNames (fun n => (rev[n]?.getD #[]) ++ (sib[n]?.getD #[]))
    let actual := snap.bfsReverseWithSiblings seedIds
    check (actual.size == expected.size)
      s!"bfsReverseWithSiblings({label}) size {actual.size} != Query.bfs size {expected.size}"
    for i in [:expected.size] do
      let (expName, expDepth, expParent?) := expected[i]!
      let (actId, actDepth, actParent?) := actual[i]!
      let actName := snap.names[actId.toNat]!
      check (actName == expName && actDepth == expDepth)
        s!"bfsReverseWithSiblings({label})[{i}] = ({actName}, {actDepth}) != ({expName}, {expDepth})"
      match expParent?, actParent? with
      | none, none => pure ()
      | some ep, some (apId, isSib) =>
        let apName := snap.names[apId.toNat]!
        check (apName == ep)
          s!"bfsReverseWithSiblings({label})[{i}] parent {apName} != {ep}"
        if isSib then
          sawSibEdge := true
          check ((sib[apName]?.getD #[]).contains actName)
            s!"Expected {actName} in commandSiblings[{apName}]"
          check (!(rev[apName]?.getD #[]).contains actName)
            s!"Reverse use edge {apName} -> {actName} must have isSiblingEdge = false"
        else
          sawUseEdge := true
          check ((rev[apName]?.getD #[]).contains actName)
            s!"Expected {actName} in rev[{apName}]"
      | _, _ =>
        throw (IO.userError s!"bfsReverseWithSiblings({label})[{i}] parent presence mismatch")
  check sawUseEdge "Expected at least one reverse use edge (isSiblingEdge = false) in Fixtures BFS"
  check sawSibEdge "Expected at least one command-sibling edge (isSiblingEdge = true) in Fixtures BFS"

  -- Duplicate and out-of-bounds seeds handled safely
  let pubId := snap.nameToId[`LeanGraphTest.Fixtures.pubHelper]!
  let dedupRes := snap.bfsReverseWithSiblings #[pubId, pubId, 0xDEADBEEF]
  let singleRes := snap.bfsReverseWithSiblings #[pubId]
  check (dedupRes == singleRes) "Duplicate / out-of-bounds seeds must not change BFS result"

  -- 5. affectedModules matches Query.affectedModules (multi-module import chain + scoping)
  let inScopeAll (m : Name) : Bool := scopes.any (·.isPrefixOf m)
  let usedIdx ← match snap.moduleIdxOf? `LeanGraphTest.Used with
    | some idx => pure idx
    | none     => throw (IO.userError "LeanGraphTest.Used missing from snapshot modules")
  let snapAffUsed := snap.affectedModules #[usedIdx]
  let queryAffUsed := affectedModules env #[`LeanGraphTest.Used] inScopeAll
  check (snapAffUsed == queryAffUsed)
    s!"affectedModules(Used) mismatch:\n  snap:  {snapAffUsed}\n  query: {queryAffUsed}"
  check (snapAffUsed.contains `LeanGraphTest.Used &&
         snapAffUsed.contains `LeanGraphTest.FileWithTransitiveImports &&
         snapAffUsed.contains `LeanGraphTest.AnotherFileWithTransitiveImports)
    s!"Expected full transitive import chain in affectedModules(Used), got {snapAffUsed}"

  let fixIdx ← match snap.moduleIdxOf? modName with
    | some idx => pure idx
    | none     => throw (IO.userError "LeanGraphTest.Fixtures missing from snapshot modules")
  check (snap.affectedModules #[fixIdx] == affectedModules env #[modName] inScopeAll)
    "affectedModules(Fixtures) must match Query.affectedModules"

  -- Tight scope filter on affectedModules
  let narrowScopes := #[`LeanGraphTest.AnotherFileWithTransitiveImports]
  let narrowSnap := { snap with scopes := narrowScopes }
  let narrowExpected := affectedModules env #[`LeanGraphTest.Used] (fun m => narrowScopes.any (·.isPrefixOf m))
  check (narrowSnap.affectedModules #[usedIdx] == narrowExpected)
    s!"Narrow-scoped affectedModules mismatch: {narrowSnap.affectedModules #[usedIdx]} != {narrowExpected}"

  -- Unrestricted scope (`scopes := #[]`) matches Query.affectedModules with default `inScope`
  let allScopeSnap := { snap with scopes := #[] }
  check (allScopeSnap.affectedModules #[usedIdx] == affectedModules env #[`LeanGraphTest.Used])
    "Unrestricted affectedModules must match Query.affectedModules default"

  -- 6. resolveUserName matches Query.resolveUserName (public, private + mod, private fallback, missing)
  let resolveCases : Array (Name × Option Name) := #[
    (`LeanGraphTest.Fixtures.pubHelper, none),
    (`LeanGraphTest.Fixtures.pubHelper, some modName),
    (`LeanGraphTest.Fixtures.privHelper, some modName),
    (`LeanGraphTest.Fixtures.privHelper, none),
    (`LeanGraphTest.Fixtures.privThm, some modName),
    (`LeanGraphTest.Fixtures.privThm, none),
    (`LeanGraphTest.Fixtures.doesNotExist, none),
    (`LeanGraphTest.Fixtures.doesNotExist, some modName)
  ]
  for (userName, mod?) in resolveCases do
    let expected? := resolveUserName env userName mod?
    let actualIds := snap.resolveUserName userName mod?
    match expected? with
    | none =>
      check actualIds.isEmpty
        s!"resolveUserName({userName}, {mod?}) expected empty, got {actualIds}"
    | some expName =>
      check (!actualIds.isEmpty)
        s!"resolveUserName({userName}, {mod?}) returned empty, expected {expName}"
      let firstName := snap.names[actualIds[0]!.toNat]!
      check (firstName == expName)
        s!"resolveUserName({userName}, {mod?}) = {firstName} != {expName}"

  -- 7. Corrupt & truncated input validation
  testSnapshotCorruptInputs synthBytes

  IO.println s!"✓ Snapshot tests passed ({snap.names.size} nodes, {bytes.size} bytes, {snap.modules.size} modules)"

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

  -- Binary IndexedSnapshot round-trip, zero-Environment queries, and corruption validation
  testSnapshotSuite env gFast

  IO.println s!"✓ UnifiedGraphTests passed ({g.nodes.size} scoped nodes verified)"

end LeanGraphTest
