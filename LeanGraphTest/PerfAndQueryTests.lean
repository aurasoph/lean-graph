/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/

import LeanGraph

/-!
# Snapshot Performance-Path & Query Tests

Tests for:
- `IndexedSnapshot.buildWith` producing byte-identical `toBytes` output to
  `IndexedSnapshot.build`, plus a golden `LGSN` v1 byte encoding
- `IndexedSnapshot.moduleFingerprint` (FNV-1a vectors, determinism, sensitivity)
- `IndexedSnapshot.validateForPlan`
- `LeanGraph.Query.bfsTagged` (primary-over-secondary, depth bounds, discovery
  order, seed deduplication, parity with `bfs` and `bfsReverseWithSiblings`)
- `IndexedSnapshot.fromBytes` rejection of corrupt / truncated inputs
-/

namespace LeanGraphTest.PerfAndQuery

open Lean
open LeanGraph.Types
open LeanGraph.Unified
open LeanGraph.Origin
open LeanGraph.Query
open LeanGraph.Snapshot

private def check (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"[PerfAndQueryTests] FAILED: {msg}")

private def hasInfix (s needle : String) : Bool :=
  (s.splitOn needle).length > 1

private def isOk {ε α : Type} : Except ε α → Bool
  | .ok _    => true
  | .error _ => false

private def mkNameToId (names : Array Name) : Std.HashMap Name UInt32 := Id.run do
  let mut m : Std.HashMap Name UInt32 := {}
  for i in [:names.size] do
    m := m.insert names[i]! i.toUInt32
  return m

private def setU32 (b : ByteArray) (pos : Nat) (v : UInt32) : ByteArray :=
  b |>.set! pos (v &&& 0xFF).toUInt8
    |>.set! (pos + 1) ((v >>> 8) &&& 0xFF).toUInt8
    |>.set! (pos + 2) ((v >>> 16) &&& 0xFF).toUInt8
    |>.set! (pos + 3) ((v >>> 24) &&& 0xFF).toUInt8

private def getU32 (b : ByteArray) (pos : Nat) : UInt32 :=
  (b.get! pos).toUInt32 ||| ((b.get! (pos + 1)).toUInt32 <<< 8) |||
  ((b.get! (pos + 2)).toUInt32 <<< 16) ||| ((b.get! (pos + 3)).toUInt32 <<< 24)

/--
Synthetic snapshot `A B C D` over two modules (`M1` imports `M0`), with one
range, reverse edge `A → B`, and siblings `C ↔ D`.

`LGSN` v1 tail layout (sizes in bytes): scopes `4 + 4`, modules
`4 + (4 + 4) + (4 + 4 + 4)`, nodes `4 + 4 * 11 + 16`, reverse CSR
`4 + 5 * 4 + 1 * 4`, sibling CSR `4 + 5 * 4 + 2 * 4`.
-/
private def synth : IndexedSnapshot :=
  let names : Array Name := #[`Pq.A, `Pq.B, `Pq.C, `Pq.D]
  { scopes        := #[`Pq]
    modules       := #[`Pq.M0, `Pq.M1]
    moduleImports := #[#[], #[0]]
    names
    nameToId      := mkNameToId names
    nodeMod       := #[0, 1, 1, noModule]
    nodeFlags     := #[flagUserWritten, flagPrivate, flagGenerated, 0]
    nodeRange     := #[some { startLine := 3, startCol := 1, endLine := 4, endCol := 9 }, none, none, none]
    revOffsets    := #[0, 1, 1, 1, 1]
    revTargets    := #[1]
    sibOffsets    := #[0, 0, 0, 1, 2]
    sibTargets    := #[3, 2] }

private def emptySnap : IndexedSnapshot :=
  { scopes := #[], modules := #[], moduleImports := #[], names := #[], nameToId := {},
    nodeMod := #[], nodeFlags := #[], nodeRange := #[],
    revOffsets := #[0], revTargets := #[], sibOffsets := #[0], sibTargets := #[] }

/-! ### `buildWith` ≡ `build` and golden `LGSN` v1 bytes -/

private def testBuildWithParity (env : Environment) : IO Unit := do
  let cases : Array (String × UnifiedGraph) := #[
    ("Fixtures", buildModuleRawGraph env `LeanGraphTest.Fixtures
      { withSigMeta := false, withKernelAux := true }),
    ("ProofDepsTests", buildModuleRawGraph env `LeanGraphTest.ProofDepsTests {}),
    ("Fixtures+ProofDeps", buildRawKernelGraph env
      { withSigMeta := false,
        moduleFilter := some (fun m => m == `LeanGraphTest.Fixtures || m == `LeanGraphTest.ProofDepsTests) })
  ]
  for (label, g) in cases do
    let names := g.nodes.toArray
    let origins := collectOrigins env names
    let scopes := #[`LeanGraphTest]
    let built := IndexedSnapshot.build env g origins scopes
    let withMaps := IndexedSnapshot.buildWith env g origins scopes
      (buildReverseIndex g (includeOverlays := false)) (commandSiblings env origins names)
    let b1 := built.toBytes
    let b2 := withMaps.toBytes
    check (b1.size == b2.size) s!"{label}: buildWith bytes size {b2.size} != build {b1.size}"
    check (b1 == b2) s!"{label}: buildWith toBytes must be byte-identical to build"
    check (built.moduleFingerprint == withMaps.moduleFingerprint)
      s!"{label}: buildWith fingerprint must equal build fingerprint"
    match IndexedSnapshot.fromBytes b2 with
    | .error e => throw (IO.userError s!"[PerfAndQueryTests] {label}: fromBytes failed: {e}")
    | .ok rt =>
      check (rt.toBytes == b1) s!"{label}: decode/re-encode must be byte-identical"
      check (rt.moduleFingerprint == built.moduleFingerprint)
        s!"{label}: fingerprint must survive LGSN round-trip"
      check (isOk (rt.validateForPlan scopes #[`LeanGraphTest.Fixtures]))
        s!"{label}: validateForPlan on a real snapshot must pass"

  -- Empty caller maps: no reverse or sibling edges, CSRs still `names.size + 1`.
  let g := buildModuleRawGraph env `LeanGraphTest.Fixtures
  let origins := collectOrigins env g.nodes.toArray
  let bare := IndexedSnapshot.buildWith env g origins #[] {} {}
  check (bare.revTargets.isEmpty && bare.sibTargets.isEmpty) "buildWith with empty maps must have no edges"
  check (bare.revOffsets.size == bare.names.size + 1 && bare.sibOffsets.size == bare.names.size + 1)
    "buildWith with empty maps must still emit names.size + 1 offsets"
  check (bare.revOffsets.all (· == 0) && bare.sibOffsets.all (· == 0))
    "buildWith with empty maps must emit all-zero offsets"
  IO.println s!"✓ buildWith ≡ build byte parity passed ({cases.size} graphs)"

/-- Golden `LGSN` v1 encoding of a one-node snapshot; guards format stability. -/
private def testGoldenBytes : IO Unit := do
  let snap : IndexedSnapshot :=
    { emptySnap with
      names := #[`a], nameToId := mkNameToId #[`a], nodeMod := #[noModule],
      nodeFlags := #[3], nodeRange := #[none],
      revOffsets := #[0, 0], sibOffsets := #[0, 0] }
  let expected := ByteArray.mk #[
    0x4C, 0x47, 0x53, 0x4E,           -- magic "LGSN"
    1, 0, 0, 0,                       -- version 1
    2, 0, 0, 0,                       -- name table: 2 entries
    0,                                -- [0] anonymous
    1, 0, 0, 0, 0, 1, 0, 0, 0, 0x61,  -- [1] .str [0] "a"
    0, 0, 0, 0,                       -- 0 scopes
    0, 0, 0, 0,                       -- 0 modules
    1, 0, 0, 0,                       -- 1 node
    1, 0, 0, 0,                       --   name id 1
    0xFF, 0xFF, 0xFF, 0xFF,           --   noModule
    3, 0,                             --   flags
    0,                                --   no range
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -- reverse CSR: 0 targets, offsets [0, 0]
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0  -- sibling CSR: 0 targets, offsets [0, 0]
  ]
  let actual := snap.toBytes
  check (actual == expected) s!"Golden LGSN v1 bytes changed: {actual.toList}"
  check (snapshotVersion == 1) "snapshotVersion must stay 1"
  match IndexedSnapshot.fromBytes expected with
  | .error e => throw (IO.userError s!"[PerfAndQueryTests] golden decode failed: {e}")
  | .ok rt =>
    check (rt.names == #[`a] && rt.nodeMod == #[noModule] && rt.nodeFlags == #[3] &&
           rt.nodeRange == #[none] && rt.revOffsets == #[0, 0] && rt.sibOffsets == #[0, 0] &&
           rt.nameToId[`a]? == some 0)
      "Golden LGSN v1 bytes must decode to the original snapshot"
  IO.println "✓ Golden LGSN v1 encoding passed"

/-! ### `moduleFingerprint` -/

private def testFingerprint : IO Unit := do
  -- Standard FNV-1a 64-bit test vectors.
  let hEmpty := fnv1a64 ByteArray.empty
  let hA := fnv1a64 "a".toUTF8
  let hFoobar := fnv1a64 "foobar".toUTF8
  check (hEmpty == 0xcbf29ce484222325) s!"fnv1a64 empty vector: {hEmpty}"
  check (hA == 0xaf63dc4c8601ec8c) s!"fnv1a64 'a' vector: {hA}"
  check (hFoobar == 0x85944171f73967e8) s!"fnv1a64 'foobar' vector: {hFoobar}"

  -- Exact hashed stream: `u32 #scopes`, scopes, `u32 #modules`, modules.
  check (emptySnap.moduleFingerprint == fnv1a64 (ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]))
    "Empty fingerprint must hash two zero u32 counts"
  let oneMod := { emptySnap with modules := #[`a], moduleImports := #[#[]] }
  check (oneMod.moduleFingerprint ==
      fnv1a64 (ByteArray.mk #[0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0x61]))
    "Fingerprint of modules=[a] must match the documented encoding"

  -- Determinism: repeated calls, independent rebuilds, and LGSN round-trips agree.
  let fp := synth.moduleFingerprint
  check (fp == synth.moduleFingerprint) "Fingerprint must be deterministic"
  let rebuilt : IndexedSnapshot := { synth with modules := #[`Pq.M0, `Pq.M1].map id }
  check (rebuilt.moduleFingerprint == fp) "Fingerprint must depend on values only"
  match IndexedSnapshot.fromBytes synth.toBytes with
  | .error e => throw (IO.userError s!"[PerfAndQueryTests] synth round-trip failed: {e}")
  | .ok rt => check (rt.moduleFingerprint == fp) "Fingerprint must survive LGSN round-trip"

  -- Insensitive to node / edge data.
  let edgesChanged := synth.withOverlayEdges #[(`Pq.B, `Pq.C)]
  check (edgesChanged.revTargets != synth.revTargets) "overlay should add an edge"
  check (edgesChanged.moduleFingerprint == fp) "Fingerprint must ignore reverse edges"
  check (({ synth with nodeFlags := #[0, 0, 0, 0] } : IndexedSnapshot).moduleFingerprint == fp)
    "Fingerprint must ignore node flags"

  -- Sensitivity: every module / scope change alters the fingerprint.
  let variants : Array (String × IndexedSnapshot) := #[
    ("renamed module", { synth with modules := #[`Pq.M0, `Pq.M2] }),
    ("reordered modules", { synth with modules := #[`Pq.M1, `Pq.M0] }),
    ("extra module", { synth with modules := #[`Pq.M0, `Pq.M1, `Pq.M2] }),
    ("dropped module", { synth with modules := #[`Pq.M0] }),
    ("changed scope", { synth with scopes := #[`Qp] }),
    ("no scopes", { synth with scopes := #[] }),
    ("scope moved to modules", { synth with scopes := #[], modules := #[`Pq, `Pq.M0, `Pq.M1] }),
    ("split component", { synth with modules := #[`Pq.M0, Name.mkStr (Name.mkStr .anonymous "Pq.M") "1"] }),
    ("num vs str", { synth with modules := #[`Pq.M0, Name.mkNum `Pq.M 1] })
  ]
  let mut seen : Std.HashSet UInt64 := ({} : Std.HashSet UInt64).insert fp
  for (label, v) in variants do
    let vfp := v.moduleFingerprint
    check (vfp != fp) s!"Fingerprint must change for {label}"
    check (!seen.contains vfp) s!"Fingerprint collision for {label}"
    seen := seen.insert vfp
  check (({ synth with modules := #[`Pq.M0, Name.mkStr `Pq.M "1"] } : IndexedSnapshot).moduleFingerprint !=
         ({ synth with modules := #[`Pq.M0, Name.mkNum `Pq.M 1] } : IndexedSnapshot).moduleFingerprint)
    "Fingerprint must distinguish .str \"1\" from .num 1"
  IO.println "✓ moduleFingerprint tests passed"

/-! ### `validateForPlan` -/

private def testValidateForPlan : IO Unit := do
  check (isOk (synth.validateForPlan #[`Pq] #[`Pq.M0, `Pq.M1])) "validateForPlan must accept matching plan"
  check (isOk (synth.validateForPlan #[`Pq] #[])) "validateForPlan must accept empty module list"
  check (isOk (synth.validateForPlan #[`Pq] #[`Pq.M1, `Pq.M1])) "validateForPlan must accept duplicate modules"
  let expectErr (label : String) (r : Except String Unit) (needle : String) : IO Unit :=
    match r with
    | .ok _ => throw (IO.userError s!"[PerfAndQueryTests] FAILED: validateForPlan accepted {label}")
    | .error e => check (hasInfix e needle) s!"validateForPlan {label}: '{e}' lacks '{needle}'"
  expectErr "mismatched scopes" (synth.validateForPlan #[`Other] #[`Pq.M0]) "scopes"
  expectErr "empty plan scopes" (synth.validateForPlan #[] #[`Pq.M0]) "scopes"
  expectErr "extra plan scope" (synth.validateForPlan #[`Pq, `Other] #[`Pq.M0]) "scopes"
  expectErr "missing module" (synth.validateForPlan #[`Pq] #[`Pq.M0, `Pq.Missing]) "Pq.Missing"
  expectErr "missing module (prefix only)" (synth.validateForPlan #[`Pq] #[`Pq]) "missing"
  -- Scope order matters (scopes must be equal, not merely the same set).
  let twoScopes := { synth with scopes := #[`Pq, `Rs] }
  check (isOk (twoScopes.validateForPlan #[`Pq, `Rs] #[])) "validateForPlan same scope order"
  expectErr "reordered scopes" (twoScopes.validateForPlan #[`Rs, `Pq] #[]) "scopes"
  IO.println "✓ validateForPlan tests passed"

/-! ### `bfsTagged` -/

private def adj (m : Std.HashMap Name (Array Name)) : Name → Array Name :=
  fun n => m[n]?.getD #[]

private def testBfsTagged : IO Unit := do
  -- primary: A→[B, D], B→[E], C→[F, G]
  -- secondary: A→[B, C, A], D→[E, G]
  let primary := adj (Std.HashMap.ofList [(`A, #[`B, `D]), (`B, #[`E]), (`C, #[`F, `G])])
  let secondary := adj (Std.HashMap.ofList [(`A, #[`B, `C, `A]), (`D, #[`E, `G])])
  let full : Array (Name × Nat × Option (Name × Bool)) := #[
    (`A, 0, none),
    (`B, 1, some (`A, false)),  -- shared A→B edge: primary wins
    (`D, 1, some (`A, false)),
    (`C, 1, some (`A, true)),   -- secondary of A runs after all of A's primary edges
    (`E, 2, some (`B, false)),  -- B expanded before D (whose secondary also reaches E)
    (`G, 2, some (`D, true)),   -- D's secondary precedes C's primary in frontier order
    (`F, 2, some (`C, false))
  ]
  let r := bfsTagged #[`A] primary secondary
  check (r == full) s!"bfsTagged full traversal: {r}"
  -- Depth bounds.
  check (bfsTagged #[`A] primary secondary (some 0) == #[(`A, 0, none)]) "bfsTagged maxDepth 0"
  check (bfsTagged #[`A] primary secondary (some 1) == full.extract 0 4) "bfsTagged maxDepth 1"
  check (bfsTagged #[`A] primary secondary (some 2) == full) "bfsTagged maxDepth 2"
  check (bfsTagged #[`A] primary secondary (some 9) == full) "bfsTagged maxDepth beyond graph"
  -- Seed deduplication: repeated seeds appear once; seeds are never re-attributed.
  let rs := bfsTagged #[`A, `A, `B, `A] primary secondary
  let expectedSeeds : Array (Name × Nat × Option (Name × Bool)) := #[
    (`A, 0, none), (`B, 0, none),
    (`D, 1, some (`A, false)), (`C, 1, some (`A, true)), (`E, 1, some (`B, false)),
    (`G, 2, some (`D, true)), (`F, 2, some (`C, false))
  ]
  check (rs == expectedSeeds) s!"bfsTagged seed dedup: {rs}"
  check (bfsTagged #[] primary secondary == #[]) "bfsTagged with no seeds must be empty"
  -- Secondary-only and primary-only reduce to plain tagged BFS.
  check (bfsTagged #[`D] (fun _ => #[]) secondary ==
         #[(`D, 0, none), (`E, 1, some (`D, true)), (`G, 1, some (`D, true))])
    "bfsTagged with empty primary"
  -- Parity with `bfs` over the concatenation (names, depths, parents).
  for md in [none, some 0, some 1, some 2] do
    for seeds in [#[`A], #[`C, `A], #[`D, `B, `D], #[`Z]] do
      let tagged := (bfsTagged seeds primary secondary md).map fun (v, d, p?) => (v, d, p?.map Prod.fst)
      let plain := bfs seeds (fun u => primary u ++ secondary u) md
      check (tagged == plain) s!"bfsTagged/bfs parity for seeds {seeds}, maxDepth {md}"
  -- Parity with `IndexedSnapshot.bfsReverseWithSiblings` on the synthetic snapshot.
  let snap := synth
  let nameOf (i : UInt32) : Name := snap.names[i.toNat]!
  let revN (n : Name) : Array Name := match snap.nameToId[n]? with
    | some i => (snap.revNeighbors i).map nameOf
    | none => #[]
  let sibN (n : Name) : Array Name := match snap.nameToId[n]? with
    | some i => (snap.sibNeighbors i).map nameOf
    | none => #[]
  for seed in ([0, 1, 2, 3] : List UInt32) do
    let viaSnap := (snap.bfsReverseWithSiblings #[seed]).map fun (v, d, p?) =>
      (nameOf v, d, p?.map fun (u, k) => (nameOf u, k))
    let viaNames := bfsTagged #[nameOf seed] revN sibN
    check (viaSnap == viaNames) s!"bfsTagged/bfsReverseWithSiblings parity from {nameOf seed}"
  IO.println "✓ bfsTagged tests passed"

/-! ### Corrupt / truncated `fromBytes` inputs -/

private def expectDecodeErr (label : String) (bytes : ByteArray) (needle : String) : IO Unit :=
  match IndexedSnapshot.fromBytes bytes with
  | .ok _ => throw (IO.userError s!"[PerfAndQueryTests] FAILED: {label}: corrupt input decoded successfully")
  | .error e => check (hasInfix e needle) s!"{label}: error '{e}' does not mention '{needle}'"

private def testCorruptInputs : IO Unit := do
  let good := synth.toBytes
  let size := good.size
  match IndexedSnapshot.fromBytes good with
  | .error e => throw (IO.userError s!"[PerfAndQueryTests] valid synth failed to decode: {e}")
  | .ok _ => pure ()

  -- Section offsets (see `synth` docstring), validated against the counts they hold.
  let sibStart := size - 32
  let revStart := sibStart - 28
  let nodeStart := revStart - 64
  let modStart := nodeStart - 24
  let scopeStart := modStart - 8
  check (getU32 good sibStart == 2 && getU32 good revStart == 1 && getU32 good nodeStart == 4 &&
         getU32 good modStart == 2 && getU32 good scopeStart == 1 && getU32 good 8 > 0)
    "Synthetic LGSN layout offsets are wrong"
  -- Name table starts with `[0] anonymous` then `[1] .str [0] "Pq"`.
  check (good.get! 12 == 0 && good.get! 13 == 1 && getU32 good 18 == 2) "Unexpected name table layout"

  -- Header
  expectDecodeErr "empty input" ByteArray.empty "unexpected EOF at offset 0 (need 1 bytes, have 0)"
  expectDecodeErr "bad magic" (good.set! 0 0x58) "invalid snapshot magic bytes"
  expectDecodeErr "bad magic (last byte)" (good.set! 3 0x00) "invalid snapshot magic bytes"
  expectDecodeErr "bad version" (setU32 good 4 2) "unsupported snapshot version 2"
  expectDecodeErr "version 0" (setU32 good 4 0) "unsupported snapshot version 0"
  expectDecodeErr "truncated magic" (good.extract 0 2) "unexpected EOF at offset 2 (need 1 bytes, have 0)"
  expectDecodeErr "truncated version" (good.extract 0 6) "unexpected EOF at offset 4 (need 4 bytes, have 2)"
  expectDecodeErr "truncated name count" (good.extract 0 10) "unexpected EOF at offset 8 (need 4 bytes, have 2)"

  -- Name table
  expectDecodeErr "huge name count" (setU32 good 8 0xFFFFFFFF) "name table requires at least"
  expectDecodeErr "bad name tag" (good.set! 12 9) "invalid Name tag 9 at entry 0"
  expectDecodeErr "forward parent id" (setU32 good 14 1) "invalid parentId 1 at name entry 1"
  expectDecodeErr "invalid UTF-8" (good.set! 22 0xFF) "invalid UTF-8 string at offset 22"
  expectDecodeErr "huge string length" (setU32 good 18 0x7FFFFFFF) "unexpected EOF at offset 22"
  expectDecodeErr "truncated name entry" (good.extract 0 20) "unexpected EOF"

  -- Scopes / modules
  expectDecodeErr "scope name id out of bounds" (setU32 good (scopeStart + 4) 0xFFFF)
    "out-of-bounds name ID 65535 in scopes"
  expectDecodeErr "huge scope count" (setU32 good scopeStart 0x40000000) "scopes requires at least"
  expectDecodeErr "truncated scopes" (good.extract 0 (scopeStart + 6)) "scopes requires at least"
  expectDecodeErr "module name id out of bounds" (setU32 good (modStart + 4) 0xFFFF)
    "out-of-bounds name ID 65535 in module[0]"
  expectDecodeErr "import index out of bounds" (setU32 good (modStart + 20) 9)
    "out-of-bounds import index 9 at module[1][0] (modCount 2)"
  expectDecodeErr "huge import count" (setU32 good (modStart + 16) 0x40000000) "module[1] imports requires at least"
  expectDecodeErr "truncated modules" (good.extract 0 (modStart + 10)) "modules requires at least"

  -- Nodes
  expectDecodeErr "huge node count" (setU32 good nodeStart 0x7FFFFFFF) "nodes requires at least"
  expectDecodeErr "node name id out of bounds" (setU32 good (nodeStart + 4) 0xFFFF)
    "out-of-bounds name ID 65535 in node[0]"
  expectDecodeErr "node module out of bounds" (setU32 good (nodeStart + 8) 7)
    "out-of-bounds module index 7 at node[0] (modCount 2)"
  expectDecodeErr "bad hasRange byte" (good.set! (nodeStart + 14) 2) "invalid hasRange byte 2 at node[0]"
  expectDecodeErr "truncated nodes" (good.extract 0 (nodeStart + 40)) "nodes requires at least"

  -- Reverse CSR: [count][off0..off4][t0]
  expectDecodeErr "huge reverse target count" (setU32 good revStart 0xFFFFFFFF) "reverse CSR requires at least"
  expectDecodeErr "nonzero initial offset" (setU32 good (revStart + 4) 1)
    "corrupt reverse CSR: initial offset must be 0"
  expectDecodeErr "non-monotonic offsets" (setU32 good (revStart + 12) 0)
    "corrupt reverse CSR: non-monotonic offset at index 2 (0 < 1)"
  expectDecodeErr "offset exceeds target count" (setU32 good (revStart + 20) 5)
    "corrupt reverse CSR: offset 5 at index 4 exceeds target count 1"
  let allZero := setU32 (setU32 (setU32 (setU32 good (revStart + 8) 0) (revStart + 12) 0) (revStart + 16) 0) (revStart + 20) 0
  expectDecodeErr "final offset mismatch" allZero "corrupt reverse CSR: final offset 0 != target count 1"
  expectDecodeErr "reverse target out of bounds" (setU32 good (revStart + 24) 9)
    "corrupt reverse CSR: target 9 at index 0 out of bounds (node count 4)"

  -- Sibling CSR: [count][off0..off4][t0][t1]
  expectDecodeErr "sibling target out of bounds" (setU32 good (sibStart + 28) 4)
    "corrupt siblings CSR: target 4 at index 1 out of bounds (node count 4)"
  expectDecodeErr "sibling non-monotonic" (setU32 good (sibStart + 20) 0)
    "corrupt siblings CSR: non-monotonic offset at index 4 (0 < 1)"
  expectDecodeErr "truncated sibling CSR" (good.extract 0 (size - 1)) "siblings CSR requires at least"

  -- Trailing data
  expectDecodeErr "one trailing byte" (good.push 0) s!"unexpected trailing data: parsed {size} bytes of {size + 1}"
  expectDecodeErr "appended snapshot" (good ++ good) "unexpected trailing data"

  -- Every strict prefix is rejected cleanly; the full buffer still decodes.
  for k in [:size] do
    match IndexedSnapshot.fromBytes (good.extract 0 k) with
    | .ok _ => throw (IO.userError s!"[PerfAndQueryTests] FAILED: {k}-byte prefix of {size} decoded")
    | .error _ => pure ()
  -- Every single-byte corruption either fails cleanly or decodes to a re-encodable snapshot.
  for i in [:size] do
    match IndexedSnapshot.fromBytes (good.set! i ((good.get! i) ^^^ 0xFF)) with
    | .ok s =>
      check (isOk (IndexedSnapshot.fromBytes s.toBytes))
        s!"byte-flip at {i} decoded but did not re-encode/decode"
    | .error _ => pure ()
  IO.println s!"✓ fromBytes corrupt-input rejection passed ({size} prefixes, {size} byte flips)"

/-- Run all performance-path, fingerprint, plan-validation, and `bfsTagged` tests. -/
def runPerfAndQueryTests (env : Environment) : IO Unit := do
  testGoldenBytes
  testBuildWithParity env
  testFingerprint
  testValidateForPlan
  testBfsTagged
  testCorruptInputs
  IO.println "✓ PerfAndQueryTests passed"

end LeanGraphTest.PerfAndQuery
