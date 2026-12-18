/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/
module

public import Lean.Environment
public import LeanGraph.Types
public import LeanGraph.Graph.Origin
import LeanGraph.Lean.Environment
import LeanGraph.Graph.Query

open Lean
open LeanGraph.Types
open LeanGraph.Origin
open LeanGraph.Query

/-!
# Binary `IndexedSnapshot` Persistence & Zero-Environment Graph Queries

Provides a compact, versioned binary snapshot (`LGSN` v1) of a Lean dependency
graph, module import DAG, declaration origin flags/ranges, reverse dependency
CSR, and command-sibling CSR.

Once persisted, downstream consumers (such as incremental corpus carving) can
load the snapshot directly via `IndexedSnapshot.load` and run `UInt32`-indexed
queries (`bfsReverseWithSiblings`, `affectedModules`, `resolveUserName`) without
loading a Lean `Environment`.

External source-only edges (e.g. from Jixia/InfoTree) can be merged into the
reverse CSR with `IndexedSnapshot.withOverlayEdges`; `IndexedSnapshot.stats`
summarizes a snapshot for diagnostics.

`IndexedSnapshot.moduleFingerprint` gives a deterministic 64-bit FNV-1a
identity of a snapshot's scopes and modules, and
`IndexedSnapshot.validateForPlan` checks a loaded snapshot against a plan's
scopes and target modules.
-/

namespace LeanGraph.Snapshot

/-- Sentinel `nodeMod` value indicating that a node has no associated module. -/
public def noModule : UInt32 := 0xFFFFFFFF

/-- Magic header bytes (`"LGSN"`) identifying a LeanGraph snapshot file. -/
public def snapshotMagic : ByteArray :=
  ByteArray.mk #[0x4C, 0x47, 0x53, 0x4E]

/-- Current binary snapshot format version. -/
public def snapshotVersion : UInt32 := 1

/--
Dense, `UInt32`-indexed graph snapshot supporting zero-`Environment` queries
and compact binary persistence.
-/
public structure IndexedSnapshot where
  /-- Editable scope prefixes (`#[]` means all modules are in scope). -/
  scopes        : Array Name
  /-- Modules in topological import order (dependencies appear before importers). -/
  modules       : Array Name
  /-- Direct imports of each module, as indices into `modules`. -/
  moduleImports : Array (Array UInt32)
  /-- Dense declaration table indexed by `NodeId = UInt32`. -/
  names         : Array Name
  /-- Reverse lookup from declaration `Name` to dense `UInt32` node ID. -/
  nameToId      : Std.HashMap Name UInt32
  /-- Defining module index in `modules` per node (`noModule` = `0xFFFFFFFF` if none). -/
  nodeMod       : Array UInt32
  /-- Packed `DeclOrigin.flags` bitfield per node. -/
  nodeFlags     : Array UInt16
  /-- Optional compact source span per node. -/
  nodeRange     : Array (Option DeclRange)
  /-- CSR offsets for reverse edges (`sig ∪ val`), length `names.size + 1`. -/
  revOffsets    : Array UInt32
  /-- CSR target node IDs for reverse edges (`dep → src`). -/
  revTargets    : Array UInt32
  /-- CSR offsets for command-sibling edges, length `names.size + 1`. -/
  sibOffsets    : Array UInt32
  /-- CSR target node IDs for command siblings (excluding self). -/
  sibTargets    : Array UInt32
  deriving Inhabited

/-- Return whether `modName` is in the snapshot's editable scopes. -/
public def IndexedSnapshot.isModuleInScope (snap : IndexedSnapshot) (modName : Name) : Bool :=
  snap.scopes.isEmpty || snap.scopes.any (·.isPrefixOf modName)

/-- Return the defining module name for `id`, or `none` if out of bounds or `noModule`. -/
public def IndexedSnapshot.moduleOf? (snap : IndexedSnapshot) (id : UInt32) : Option Name := do
  let mIdx ← snap.nodeMod[id.toNat]?
  if mIdx == noModule then none
  else snap.modules[mIdx.toNat]?

/-- Look up the topological module index of `modName`, if present in `snap.modules`. -/
public def IndexedSnapshot.moduleIdxOf? (snap : IndexedSnapshot) (modName : Name) : Option UInt32 :=
  snap.modules.findIdx? (· == modName) |>.map Nat.toUInt32

/-- Returns the CSR slice for `id`, or `#[]` if out of bounds or malformed. -/
private def csrSlice (offsets targets : Array UInt32) (id : UInt32) : Array UInt32 :=
  let idx := id.toNat
  if h : idx + 1 < offsets.size then
    let lo := offsets[idx].toNat
    let hi := offsets[idx + 1].toNat
    if hi <= lo || hi > targets.size then #[]
    else targets.extract lo hi
  else
    #[]

/-- Return the reverse dependency neighbor IDs (`dep → src`) for `id`. -/
public def IndexedSnapshot.revNeighbors (snap : IndexedSnapshot) (id : UInt32) : Array UInt32 :=
  csrSlice snap.revOffsets snap.revTargets id

/-- Return the command-sibling neighbor IDs for `id`. -/
public def IndexedSnapshot.sibNeighbors (snap : IndexedSnapshot) (id : UInt32) : Array UInt32 :=
  csrSlice snap.sibOffsets snap.sibTargets id

/-- Return whether node `id` has the `flagGenerated` bit set. -/
public def IndexedSnapshot.isGenerated (snap : IndexedSnapshot) (id : UInt32) : Bool :=
  match snap.nodeFlags[id.toNat]? with
  | some f => (f &&& flagGenerated) != 0
  | none   => false

/-- Return whether node `id` has the `flagPrivate` bit set. -/
public def IndexedSnapshot.isPrivate (snap : IndexedSnapshot) (id : UInt32) : Bool :=
  match snap.nodeFlags[id.toNat]? with
  | some f => (f &&& flagPrivate) != 0
  | none   => false

/-! ### Construction from `Environment`, `UnifiedGraph`, and `DeclOrigin` -/

/--
Build a dense, `UInt32`-indexed `IndexedSnapshot` from `env`, `graph`, `origins`,
`scopes`, and caller-supplied reverse-index / command-sibling maps.

Use this instead of `IndexedSnapshot.build` when `revMap` and `sibMap` have
already been computed (e.g. by a corpus planner that also uses them directly),
so they are not rebuilt and do not double peak memory on large environments.

- Module DAG is preserved in topological import order from `env.header.moduleNames`
  and `env.header.moduleData` (plus `env.header.mainModule` when non-anonymous).
- Reverse CSR encodes `revMap` (`dep ↦ users`), in each array's order; users that
  are not nodes of `graph` are dropped.
- Sibling CSR encodes `sibMap` (`member ↦ command group`), in each array's order;
  self-edges and non-node members are dropped.

`IndexedSnapshot.build env graph origins scopes` is exactly
`buildWith env graph origins scopes (buildReverseIndex graph (includeOverlays := false))
(commandSiblings env origins graph.nodes.toArray)`.
-/
public def IndexedSnapshot.buildWith (env : Environment) (graph : UnifiedGraph)
    (origins : Std.HashMap Name DeclOrigin) (scopes : Array Name)
    (revMap : Std.HashMap Name (Array Name))
    (sibMap : Std.HashMap Name (Array Name)) : IndexedSnapshot := Id.run do
  -- 1. Build topologically ordered module DAG
  let importedCount := env.header.moduleNames.size
  let mut modules : Array Name := Array.emptyWithCapacity (importedCount + 1)
  let mut modToIdx : Std.HashMap Name UInt32 := Std.HashMap.emptyWithCapacity (importedCount + 1)
  for h : i in 0...importedCount do
    let mod := env.header.moduleNames[i]
    modules := modules.push mod
    modToIdx := modToIdx.insert mod i.toUInt32

  let mut moduleImports : Array (Array UInt32) := Array.emptyWithCapacity (importedCount + 1)
  for i in 0...importedCount do
    let mut imps : Array UInt32 := #[]
    if let some data := env.header.moduleData[i]? then
      imps := Array.emptyWithCapacity data.imports.size
      for imp in data.imports do
        if let some idx := modToIdx[imp.module]? then
          if !imps.contains idx then
            imps := imps.push idx
    moduleImports := moduleImports.push imps

  let mainMod := env.header.mainModule
  if !mainMod.isAnonymous && !modToIdx.contains mainMod then
    let mainIdx := modules.size.toUInt32
    modules := modules.push mainMod
    modToIdx := modToIdx.insert mainMod mainIdx
    let mut imps : Array UInt32 := Array.emptyWithCapacity env.header.imports.size
    for imp in env.header.imports do
      if let some idx := modToIdx[imp.module]? then
        if !imps.contains idx then
          imps := imps.push idx
    moduleImports := moduleImports.push imps

  -- 2. Dense UInt32 node table and per-node metadata
  let names : Array Name := graph.nodes.toArray
  let n := names.size
  let mut nameToId : Std.HashMap Name UInt32 := Std.HashMap.emptyWithCapacity n
  let mut nodeMod : Array UInt32 := Array.emptyWithCapacity n
  let mut nodeFlags : Array UInt16 := Array.emptyWithCapacity n
  let mut nodeRange : Array (Option DeclRange) := Array.emptyWithCapacity n

  for h : i in 0...n do
    let name := names[i]
    nameToId := nameToId.insert name i.toUInt32
    let mIdx : UInt32 :=
      match graph.nodeModules.find? name <|> env.moduleOf? name with
      | some mod => (modToIdx[mod]?).getD noModule
      | none     => noModule
    nodeMod := nodeMod.push mIdx
    let origin? := origins[name]?
    let baseFlags : UInt16 := (origin?.map (·.flags)).getD 0
    let flags : UInt16 := if isPrivateName name then baseFlags ||| flagPrivate else baseFlags
    nodeFlags := nodeFlags.push flags
    nodeRange := nodeRange.push (origin?.bind (·.range?))

  -- 3. Reverse dependency CSR (from `revMap`)
  let mut revOffsets : Array UInt32 := Array.emptyWithCapacity (n + 1)
  let mut revTargets : Array UInt32 := #[]
  for h : i in 0...n do
    revOffsets := revOffsets.push revTargets.size.toUInt32
    let name := names[i]
    if let some users := revMap[name]? then
      for user in users do
        if let some uId := nameToId[user]? then
          revTargets := revTargets.push uId
  revOffsets := revOffsets.push revTargets.size.toUInt32

  -- 4. Command siblings CSR (from `sibMap`, excluding self)
  let mut sibOffsets : Array UInt32 := Array.emptyWithCapacity (n + 1)
  let mut sibTargets : Array UInt32 := #[]
  for h : i in 0...n do
    sibOffsets := sibOffsets.push sibTargets.size.toUInt32
    let name := names[i]
    let selfId := i.toUInt32
    if let some group := sibMap[name]? then
      for sibling in group do
        if let some sId := nameToId[sibling]? then
          if sId != selfId then
            sibTargets := sibTargets.push sId
  sibOffsets := sibOffsets.push sibTargets.size.toUInt32

  return {
    scopes
    modules
    moduleImports
    names
    nameToId
    nodeMod
    nodeFlags
    nodeRange
    revOffsets
    revTargets
    sibOffsets
    sibTargets
  }

/--
Build a dense, `UInt32`-indexed `IndexedSnapshot` from `env`, `graph`, `origins`,
and `scopes`.

- Module DAG is preserved in topological import order from `env.header.moduleNames`
  and `env.header.moduleData` (plus `env.header.mainModule` when non-anonymous).
- Reverse CSR encodes `Query.buildReverseIndex graph (includeOverlays := false)`.
- Sibling CSR encodes `Query.commandSiblings env origins names` (excluding self-edges).

If the reverse index and sibling map are already available, call
`IndexedSnapshot.buildWith` to avoid recomputing them.
-/
public def IndexedSnapshot.build (env : Environment) (graph : UnifiedGraph)
    (origins : Std.HashMap Name DeclOrigin) (scopes : Array Name) : IndexedSnapshot :=
  IndexedSnapshot.buildWith env graph origins scopes
    (buildReverseIndex graph (includeOverlays := false))
    (commandSiblings env origins graph.nodes.toArray)

/-! ### Diagnostics -/

/-- Summary counts of an `IndexedSnapshot`, for CLI output and diagnostics. -/
public structure SnapshotStats where
  /-- Number of declaration nodes (`names.size`). -/
  nodeCount        : Nat
  /-- Number of modules in the import DAG. -/
  moduleCount      : Nat
  /-- Number of reverse dependency edges (`revTargets.size`, including overlays). -/
  revEdgeCount     : Nat
  /-- Number of directed command-sibling edges (`sibTargets.size`). -/
  sibEdgeCount     : Nat
  /-- Number of nodes with the `flagUserWritten` bit set. -/
  userWrittenCount : Nat
  /-- Number of nodes with the `flagPrivate` bit set. -/
  privateCount     : Nat
  deriving Inhabited, BEq, Repr

/-- Render `SnapshotStats` as a single human-readable line. -/
public def SnapshotStats.render (s : SnapshotStats) : String :=
  s!"nodes={s.nodeCount} modules={s.moduleCount} revEdges={s.revEdgeCount} " ++
  s!"sibEdges={s.sibEdgeCount} userWritten={s.userWrittenCount} private={s.privateCount}"

public instance : ToString SnapshotStats := ⟨SnapshotStats.render⟩

/-- Compute `SnapshotStats` for `snap` in a single pass over `nodeFlags`. -/
public def IndexedSnapshot.stats (snap : IndexedSnapshot) : SnapshotStats := Id.run do
  let mut userWritten : Nat := 0
  let mut priv : Nat := 0
  for f in snap.nodeFlags do
    if (f &&& flagUserWritten) != 0 then userWritten := userWritten + 1
    if (f &&& flagPrivate) != 0 then priv := priv + 1
  return {
    nodeCount        := snap.names.size
    moduleCount      := snap.modules.size
    revEdgeCount     := snap.revTargets.size
    sibEdgeCount     := snap.sibTargets.size
    userWrittenCount := userWritten
    privateCount     := priv
  }

/-! ### Snapshot Identity: Module Fingerprint & Plan Validation -/

private def fnvOffsetBasis : UInt64 := 0xcbf29ce484222325
private def fnvPrime : UInt64 := 0x100000001b3

@[inline] private def fnvByte (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * fnvPrime

private def fnvU32 (h : UInt64) (v : UInt32) : UInt64 :=
  let h := fnvByte h (v &&& 0xFF).toUInt8
  let h := fnvByte h ((v >>> 8) &&& 0xFF).toUInt8
  let h := fnvByte h ((v >>> 16) &&& 0xFF).toUInt8
  fnvByte h ((v >>> 24) &&& 0xFF).toUInt8

private def fnvU64 (h : UInt64) (v : UInt64) : UInt64 :=
  let h := fnvU32 h (v &&& 0xFFFFFFFF).toUInt32
  fnvU32 h ((v >>> 32) &&& 0xFFFFFFFF).toUInt32

private def fnvBytes (h : UInt64) (bytes : ByteArray) : UInt64 := Id.run do
  let mut h := h
  for hIdx : i in 0...bytes.size do
    h := fnvByte h bytes[i]
  return h

/-- Standard 64-bit FNV-1a hash of `bytes` (offset basis `0xcbf29ce484222325`). -/
public def fnv1a64 (bytes : ByteArray) : UInt64 :=
  fnvBytes fnvOffsetBasis bytes

/--
Hash a `Name` with an unambiguous, prefix-free encoding: the anonymous root is
tag `0`; `.str p s` is `p`, tag `1`, UTF-8 length (`u32` LE), UTF-8 bytes;
`.num p k` is `p`, tag `2`, `k` (`u64` LE). Mirrors the `LGSN` name table.
-/
private def fnvName (h : UInt64) : Name → UInt64
  | .anonymous => fnvByte h 0
  | .str p s =>
    let utf8 := s.toUTF8
    fnvBytes (fnvU32 (fnvByte (fnvName h p) 1) utf8.size.toUInt32) utf8
  | .num p k => fnvU64 (fnvByte (fnvName h p) 2) k.toUInt64

/--
Deterministic 64-bit FNV-1a fingerprint of the snapshot's `scopes` and
`modules` (in order), for O(1) snapshot-identity checks by downstream consumers.

The hashed stream is `u32 scopes.size`, each scope `Name`, `u32 modules.size`,
each module `Name`, using the prefix-free `Name` encoding of the `LGSN` name
table. It depends only on names (never on hash-map iteration order, pointers,
or `toString` escaping), so it is stable across processes, platforms, and Lean
versions. Declaration nodes and edges are not hashed. This is a pure function
of the snapshot; the `LGSN` v1 byte format is unchanged.
-/
public def IndexedSnapshot.moduleFingerprint (snap : IndexedSnapshot) : UInt64 := Id.run do
  let mut h := fnvOffsetBasis
  h := fnvU32 h snap.scopes.size.toUInt32
  for s in snap.scopes do
    h := fnvName h s
  h := fnvU32 h snap.modules.size.toUInt32
  for m in snap.modules do
    h := fnvName h m
  return h

/--
Check that `snap` is usable for a plan with editable `planScopes` and target
`planModules`:
- `snap.scopes` must equal `planScopes` exactly (same names, same order);
- every module in `planModules` must appear in `snap.modules`.

Returns `.error` with a description of the first mismatch found.
-/
public def IndexedSnapshot.validateForPlan (snap : IndexedSnapshot)
    (planScopes planModules : Array Name) : Except String Unit := do
  if snap.scopes != planScopes then
    throw s!"snapshot scopes {snap.scopes} do not match plan scopes {planScopes}"
  let known : Std.HashSet Name := snap.modules.foldl (·.insert ·) {}
  for mod in planModules do
    unless known.contains mod do
      throw s!"plan module {mod} is missing from snapshot ({snap.modules.size} modules)"

/-! ### External Edge Overlays -/

/--
Return the reverse-edge slice bounds `[lo, hi)` of node `i`, clamped to
`revTargets.size` so malformed offsets never index out of bounds.
-/
private def IndexedSnapshot.revBounds (snap : IndexedSnapshot) (i : Nat) : Nat × Nat :=
  let lo := min (snap.revOffsets.getD i 0).toNat snap.revTargets.size
  let hi := min (snap.revOffsets.getD (i + 1) lo.toUInt32).toNat snap.revTargets.size
  (lo, max lo hi)

/--
Overlay external reverse dependency edges onto `snap`.

Each `(dep, src)` in `extraRevEdges` adds a reverse edge `dep → src` ("`src`
uses `dep`"), so `bfsReverseWithSiblings` from `dep` reaches `src`. This lets
source-only edges that the kernel never sees — e.g. Jixia/InfoTree `simp`
lemma uses, `attribute [...]`, `open`, `notation` — plug into the same
zero-`Environment` reverse-query engine.

- Pairs where `dep` or `src` is not a node of `snap` are ignored.
- Self-loops (`dep == src`) are ignored (they never change reachability).
- Edges already present in `revOffsets`/`revTargets`, and duplicates within
  `extraRevEdges`, are added at most once.
- Existing reverse edges keep their original order; new edges for each `dep`
  are appended after them in input order, so BFS discovery order and parent
  attribution for kernel edges are unchanged.
- The reverse CSR is rebuilt with exactly `names.size + 1` offsets; all other
  fields (including command siblings) are untouched.

The result is an ordinary `IndexedSnapshot`: `toBytes`/`fromBytes` (`LGSN` v1)
round-trip it unchanged, and overlay edges become indistinguishable from
kernel edges after serialization.
-/
public def IndexedSnapshot.withOverlayEdges (snap : IndexedSnapshot)
    (extraRevEdges : Array (Name × Name)) : IndexedSnapshot := Id.run do
  let n := snap.names.size
  -- 1. Resolve names to node IDs, grouping new targets per `dep` (in input order).
  let mut extra : Std.HashMap UInt32 (Array UInt32) := {}
  for (dep, src) in extraRevEdges do
    let some dId := snap.nameToId[dep]? | continue
    let some sId := snap.nameToId[src]? | continue
    if dId == sId || dId.toNat >= n || sId.toNat >= n then continue
    extra := extra.alter dId fun
      | some xs => some (xs.push sId)
      | none    => some #[sId]
  if extra.isEmpty then
    return snap

  -- 2. Rebuild the reverse CSR, deduplicating overlay targets against the
  --    existing slice and against each other.
  let mut revOffsets : Array UInt32 := Array.emptyWithCapacity (n + 1)
  let mut revTargets : Array UInt32 := Array.emptyWithCapacity snap.revTargets.size
  for i in 0...n do
    revOffsets := revOffsets.push revTargets.size.toUInt32
    let (lo, hi) := snap.revBounds i
    let existing := snap.revTargets.extract lo hi
    revTargets := revTargets ++ existing
    if let some adds := extra[i.toUInt32]? then
      let mut seen : Std.HashSet UInt32 :=
        existing.foldl (init := Std.HashSet.emptyWithCapacity existing.size) (·.insert ·)
      for t in adds do
        let (has, seen') := seen.containsThenInsert t
        seen := seen'
        if !has then
          revTargets := revTargets.push t
  revOffsets := revOffsets.push revTargets.size.toUInt32
  return { snap with revOffsets, revTargets }

/-! ### Compact Versioned Binary Serialization (`LGSN` v1) -/

private structure NamePool where
  entries : Array Name
  map     : Std.HashMap Name UInt32

private def NamePool.empty (cap : Nat := 0) : NamePool :=
  { entries := Array.emptyWithCapacity cap
    map     := Std.HashMap.emptyWithCapacity cap }

/--
Intern `n` and all its prefixes into `pool`, guaranteeing every parent appears
at an index strictly smaller than its child.
-/
private def NamePool.intern (pool : NamePool) (n : Name) : UInt32 × NamePool :=
  match pool.map[n]? with
  | some id => (id, pool)
  | none =>
    match n with
    | .anonymous =>
      let id := pool.entries.size.toUInt32
      (id, { entries := pool.entries.push n, map := pool.map.insert n id })
    | .str parent _ =>
      let (_, pool) := pool.intern parent
      let id := pool.entries.size.toUInt32
      (id, { entries := pool.entries.push n, map := pool.map.insert n id })
    | .num parent _ =>
      let (_, pool) := pool.intern parent
      let id := pool.entries.size.toUInt32
      (id, { entries := pool.entries.push n, map := pool.map.insert n id })

private def pushU16LE (buf : ByteArray) (v : UInt16) : ByteArray :=
  buf
    |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8

private def pushU32LE (buf : ByteArray) (v : UInt32) : ByteArray :=
  buf
    |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 24) &&& 0xFF).toUInt8

private def pushU64LE (buf : ByteArray) (v : UInt64) : ByteArray :=
  buf
    |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 24) &&& 0xFF).toUInt8
    |>.push ((v >>> 32) &&& 0xFF).toUInt8
    |>.push ((v >>> 40) &&& 0xFF).toUInt8
    |>.push ((v >>> 48) &&& 0xFF).toUInt8
    |>.push ((v >>> 56) &&& 0xFF).toUInt8

/-- Serialize an `IndexedSnapshot` to the compact `LGSN` v1 binary format. -/
public def IndexedSnapshot.toBytes (snap : IndexedSnapshot) : ByteArray := Id.run do
  let n := snap.names.size
  let m := snap.modules.size

  -- 1. Intern all names (scopes, modules, nodes) into a prefix-deduplicated table
  let mut pool := NamePool.empty (snap.scopes.size + m + n * 2 + 1)
  let mut scopeIds : Array UInt32 := Array.emptyWithCapacity snap.scopes.size
  for s in snap.scopes do
    let (id, p) := pool.intern s
    pool := p
    scopeIds := scopeIds.push id

  let mut modNameIds : Array UInt32 := Array.emptyWithCapacity m
  for mod in snap.modules do
    let (id, p) := pool.intern mod
    pool := p
    modNameIds := modNameIds.push id

  let mut nodeNameIds : Array UInt32 := Array.emptyWithCapacity n
  for name in snap.names do
    let (id, p) := pool.intern name
    pool := p
    nodeNameIds := nodeNameIds.push id

  -- Estimate output capacity to minimize reallocations
  let estCap :=
    64 +
    pool.entries.size * 24 +
    snap.scopes.size * 4 +
    m * 16 +
    n * 24 +
    (snap.revTargets.size + snap.sibTargets.size) * 4
  let mut buf := ByteArray.emptyWithCapacity estCap

  -- 2. Header: magic "LGSN" + version 1
  buf := buf ++ snapshotMagic
  buf := pushU32LE buf snapshotVersion

  -- 3. Parent-indexed Name table
  buf := pushU32LE buf pool.entries.size.toUInt32
  for entry in pool.entries do
    match entry with
    | .anonymous =>
      buf := buf.push 0
    | .str parent s =>
      let pid := pool.map.getD parent 0
      let utf8 := s.toUTF8
      buf := buf.push 1
      buf := pushU32LE buf pid
      buf := pushU32LE buf utf8.size.toUInt32
      buf := buf ++ utf8
    | .num parent k =>
      let pid := pool.map.getD parent 0
      buf := buf.push 2
      buf := pushU32LE buf pid
      buf := pushU64LE buf k.toUInt64

  -- 4. Scopes
  buf := pushU32LE buf scopeIds.size.toUInt32
  for id in scopeIds do
    buf := pushU32LE buf id

  -- 5. Module DAG
  buf := pushU32LE buf m.toUInt32
  for h : i in 0...modNameIds.size do
    buf := pushU32LE buf modNameIds[i]
    let imps := snap.moduleImports.getD i #[]
    buf := pushU32LE buf imps.size.toUInt32
    for imp in imps do
      buf := pushU32LE buf imp

  -- 6. Node metadata
  buf := pushU32LE buf n.toUInt32
  for h : i in 0...nodeNameIds.size do
    buf := pushU32LE buf nodeNameIds[i]
    buf := pushU32LE buf (snap.nodeMod.getD i noModule)
    buf := pushU16LE buf (snap.nodeFlags.getD i 0)
    match snap.nodeRange.getD i none with
    | none =>
      buf := buf.push 0
    | some r =>
      buf := buf.push 1
      buf := pushU32LE buf r.startLine
      buf := pushU32LE buf r.startCol
      buf := pushU32LE buf r.endLine
      buf := pushU32LE buf r.endCol

  -- 7. Reverse edges CSR
  let revTargetCount := snap.revTargets.size.toUInt32
  buf := pushU32LE buf revTargetCount
  for i in 0...(n + 1) do
    buf := pushU32LE buf (snap.revOffsets.getD i revTargetCount)
  for t in snap.revTargets do
    buf := pushU32LE buf t

  -- 8. Command siblings CSR
  let sibTargetCount := snap.sibTargets.size.toUInt32
  buf := pushU32LE buf sibTargetCount
  for i in 0...(n + 1) do
    buf := pushU32LE buf (snap.sibOffsets.getD i sibTargetCount)
  for t in snap.sibTargets do
    buf := pushU32LE buf t

  return buf

/-! #### Direct-index decoding helpers

The decoder threads an explicit `pos : Nat` cursor through `Except String`
instead of a `StateT Nat (Except String)` monad, so reads never allocate
state tuples. Every checked reader validates `pos + width ≤ bytes.size` and
reports the same EOF message as the original stateful decoder; the unchecked
`*At` readers are only used after a bulk `checkRemaining` has proven the whole
region in bounds.
-/

private def eofError (bytes : ByteArray) (pos need : Nat) : String :=
  s!"unexpected EOF at offset {pos} (need {need} bytes, have {bytes.size - pos})"

private def checkRemaining (bytes : ByteArray) (pos minBytes : Nat) (label : String) :
    Except String Unit :=
  if minBytes > bytes.size - pos then
    throw s!"corrupt snapshot: {label} requires at least {minBytes} bytes, only {bytes.size - pos} remain"
  else
    pure ()

@[inline] private def u16At (bytes : ByteArray) (pos : Nat) (h : pos + 2 ≤ bytes.size) : UInt16 :=
  bytes[pos].toUInt16 ||| (bytes[pos + 1].toUInt16 <<< 8)

@[inline] private def u32At (bytes : ByteArray) (pos : Nat) (h : pos + 4 ≤ bytes.size) : UInt32 :=
  bytes[pos].toUInt32 |||
  (bytes[pos + 1].toUInt32 <<< 8) |||
  (bytes[pos + 2].toUInt32 <<< 16) |||
  (bytes[pos + 3].toUInt32 <<< 24)

@[inline] private def u64At (bytes : ByteArray) (pos : Nat) (h : pos + 8 ≤ bytes.size) : UInt64 :=
  bytes[pos].toUInt64 |||
  (bytes[pos + 1].toUInt64 <<< 8) |||
  (bytes[pos + 2].toUInt64 <<< 16) |||
  (bytes[pos + 3].toUInt64 <<< 24) |||
  (bytes[pos + 4].toUInt64 <<< 32) |||
  (bytes[pos + 5].toUInt64 <<< 40) |||
  (bytes[pos + 6].toUInt64 <<< 48) |||
  (bytes[pos + 7].toUInt64 <<< 56)

/-- Bounds-checked `UInt8` read at `pos` (caller advances `pos` by 1). -/
@[inline] private def readU8 (bytes : ByteArray) (pos : Nat) : Except String UInt8 :=
  if h : pos < bytes.size then pure bytes[pos] else throw (eofError bytes pos 1)

/-- Bounds-checked little-endian `UInt16` read at `pos` (caller advances `pos` by 2). -/
@[inline] private def readU16LE (bytes : ByteArray) (pos : Nat) : Except String UInt16 :=
  if h : pos + 2 ≤ bytes.size then pure (u16At bytes pos h) else throw (eofError bytes pos 2)

/-- Bounds-checked little-endian `UInt32` read at `pos` (caller advances `pos` by 4). -/
@[inline] private def readU32LE (bytes : ByteArray) (pos : Nat) : Except String UInt32 :=
  if h : pos + 4 ≤ bytes.size then pure (u32At bytes pos h) else throw (eofError bytes pos 4)

/-- Bounds-checked little-endian `UInt64` read at `pos` (caller advances `pos` by 8). -/
@[inline] private def readU64LE (bytes : ByteArray) (pos : Nat) : Except String UInt64 :=
  if h : pos + 8 ≤ bytes.size then pure (u64At bytes pos h) else throw (eofError bytes pos 8)

/-- Bounds- and UTF-8-checked string read of `len` bytes at `pos` (caller advances by `len`). -/
private def readUTF8 (bytes : ByteArray) (pos len : Nat) : Except String String :=
  if pos + len > bytes.size then
    throw (eofError bytes pos len)
  else
    match String.fromUTF8? (bytes.extract pos (pos + len)) with
    | some s => pure s
    | none   => throw s!"invalid UTF-8 string at offset {pos} (len {len})"

/-- Read a `UInt32` name-table index at `pos` and resolve it (caller advances `pos` by 4). -/
@[inline] private def readNameId (bytes : ByteArray) (pos : Nat) (nameTable : Array Name)
    (ctx : String) : Except String Name := do
  let id ← readU32LE bytes pos
  if h : id.toNat < nameTable.size then
    return nameTable[id.toNat]
  else
    throw s!"out-of-bounds name ID {id} in {ctx} (name table size {nameTable.size})"

/--
Decode a CSR block starting at `pos0`, returning `(offsets, targets, endPos)`.
Checks: bulk length, initial offset `0`, monotonicity, offsets `≤ targetCount`,
final offset `= targetCount`, and every target `< nodeCount`.
-/
private def readCSR (bytes : ByteArray) (pos0 : Nat) (nodeCount : Nat) (label : String) :
    Except String (Array UInt32 × Array UInt32 × Nat) := do
  let mut pos := pos0
  let targetCount := (← readU32LE bytes pos).toNat
  pos := pos + 4
  let offsetCount := nodeCount + 1
  checkRemaining bytes pos (offsetCount * 4 + targetCount * 4) s!"{label} CSR"
  -- The bulk check above proves every offset/target read below is in bounds.
  let mut offsets : Array UInt32 := Array.emptyWithCapacity offsetCount
  let mut prev : UInt32 := 0
  for i in 0...offsetCount do
    let off ← readU32LE bytes pos
    pos := pos + 4
    if i == 0 && off != 0 then
      throw s!"corrupt {label} CSR: initial offset must be 0, got {off}"
    if off < prev then
      throw s!"corrupt {label} CSR: non-monotonic offset at index {i} ({off} < {prev})"
    if off.toNat > targetCount then
      throw s!"corrupt {label} CSR: offset {off} at index {i} exceeds target count {targetCount}"
    prev := off
    offsets := offsets.push off
  if prev.toNat != targetCount then
    throw s!"corrupt {label} CSR: final offset {prev} != target count {targetCount}"
  let mut targets : Array UInt32 := Array.emptyWithCapacity targetCount
  for i in 0...targetCount do
    let tgt ← readU32LE bytes pos
    pos := pos + 4
    if tgt.toNat >= nodeCount then
      throw s!"corrupt {label} CSR: target {tgt} at index {i} out of bounds (node count {nodeCount})"
    targets := targets.push tgt
  return (offsets, targets, pos)

/--
Deserialize an `IndexedSnapshot` from the `LGSN` v1 binary format.
Validates magic, version, UTF-8, array bounds, and CSR invariants cleanly
without panicking on corrupt or truncated inputs.

The decoder uses a direct `pos : Nat` cursor over `bytes` (no `StateT`), with
the same checks and error messages as the original stateful decoder.
-/
public def IndexedSnapshot.fromBytes (bytes : ByteArray) : Except String IndexedSnapshot := do
  let mut pos : Nat := 0
  -- 1. Header (magic read byte-by-byte so truncation reports the exact offset)
  let m0 ← readU8 bytes pos
  let m1 ← readU8 bytes (pos + 1)
  let m2 ← readU8 bytes (pos + 2)
  let m3 ← readU8 bytes (pos + 3)
  pos := pos + 4
  if m0 != 0x4C || m1 != 0x47 || m2 != 0x53 || m3 != 0x4E then
    throw s!"invalid snapshot magic bytes: [{m0}, {m1}, {m2}, {m3}] (expected LGSN)"
  let ver ← readU32LE bytes pos
  pos := pos + 4
  if ver != snapshotVersion then
    throw s!"unsupported snapshot version {ver} (expected {snapshotVersion})"

  -- 2. Name table
  let nameCount := (← readU32LE bytes pos).toNat
  pos := pos + 4
  checkRemaining bytes pos nameCount "name table"
  let mut nameTable : Array Name := Array.emptyWithCapacity nameCount
  for i in 0...nameCount do
    let tag ← readU8 bytes pos
    pos := pos + 1
    match tag with
    | 0 =>
      nameTable := nameTable.push .anonymous
    | 1 =>
      let parentId ← readU32LE bytes pos
      pos := pos + 4
      if h : parentId.toNat < nameTable.size then
        let parent := nameTable[parentId.toNat]
        let len := (← readU32LE bytes pos).toNat
        pos := pos + 4
        let s ← readUTF8 bytes pos len
        pos := pos + len
        nameTable := nameTable.push (.str parent s)
      else
        throw s!"invalid parentId {parentId} at name entry {i}"
    | 2 =>
      let parentId ← readU32LE bytes pos
      pos := pos + 4
      if h : parentId.toNat < nameTable.size then
        let parent := nameTable[parentId.toNat]
        let val ← readU64LE bytes pos
        pos := pos + 8
        nameTable := nameTable.push (.num parent val.toNat)
      else
        throw s!"invalid parentId {parentId} at name entry {i}"
    | _ =>
      throw s!"invalid Name tag {tag} at entry {i}"

  -- 3. Scopes
  let scopeCount := (← readU32LE bytes pos).toNat
  pos := pos + 4
  checkRemaining bytes pos (scopeCount * 4) "scopes"
  let mut scopes : Array Name := Array.emptyWithCapacity scopeCount
  for _ in 0...scopeCount do
    let scope ← readNameId bytes pos nameTable "scopes"
    pos := pos + 4
    scopes := scopes.push scope

  -- 4. Module DAG
  let modCount := (← readU32LE bytes pos).toNat
  pos := pos + 4
  checkRemaining bytes pos (modCount * 8) "modules"
  let mut modules : Array Name := Array.emptyWithCapacity modCount
  let mut moduleImports : Array (Array UInt32) := Array.emptyWithCapacity modCount
  for i in 0...modCount do
    let modName ← readNameId bytes pos nameTable s!"module[{i}]"
    pos := pos + 4
    modules := modules.push modName
    let impCount := (← readU32LE bytes pos).toNat
    pos := pos + 4
    checkRemaining bytes pos (impCount * 4) s!"module[{i}] imports"
    let mut imps : Array UInt32 := Array.emptyWithCapacity impCount
    for j in 0...impCount do
      let impIdx ← readU32LE bytes pos
      pos := pos + 4
      if impIdx.toNat >= modCount then
        throw s!"out-of-bounds import index {impIdx} at module[{i}][{j}] (modCount {modCount})"
      imps := imps.push impIdx
    moduleImports := moduleImports.push imps

  -- 5. Node metadata
  let nodeCount := (← readU32LE bytes pos).toNat
  pos := pos + 4
  checkRemaining bytes pos (nodeCount * 11) "nodes"
  let mut names : Array Name := Array.emptyWithCapacity nodeCount
  let mut nameToId : Std.HashMap Name UInt32 := Std.HashMap.emptyWithCapacity nodeCount
  let mut nodeMod : Array UInt32 := Array.emptyWithCapacity nodeCount
  let mut nodeFlags : Array UInt16 := Array.emptyWithCapacity nodeCount
  let mut nodeRange : Array (Option DeclRange) := Array.emptyWithCapacity nodeCount
  for i in 0...nodeCount do
    let name ← readNameId bytes pos nameTable s!"node[{i}]"
    pos := pos + 4
    let modIdx ← readU32LE bytes pos
    pos := pos + 4
    if modIdx != noModule && modIdx.toNat >= modCount then
      throw s!"out-of-bounds module index {modIdx} at node[{i}] (modCount {modCount})"
    let flags ← readU16LE bytes pos
    pos := pos + 2
    let hasRange ← readU8 bytes pos
    pos := pos + 1
    let mut range? : Option DeclRange := none
    match hasRange with
    | 0 => pure ()
    | 1 =>
      let startLine ← readU32LE bytes pos
      let startCol  ← readU32LE bytes (pos + 4)
      let endLine   ← readU32LE bytes (pos + 8)
      let endCol    ← readU32LE bytes (pos + 12)
      pos := pos + 16
      range? := some { startLine, startCol, endLine, endCol }
    | _ =>
      throw s!"invalid hasRange byte {hasRange} at node[{i}]"
    names := names.push name
    nameToId := nameToId.insert name i.toUInt32
    nodeMod := nodeMod.push modIdx
    nodeFlags := nodeFlags.push flags
    nodeRange := nodeRange.push range?

  -- 6. Reverse & sibling CSRs
  let (revOffsets, revTargets, posAfterRev) ← readCSR bytes pos nodeCount "reverse"
  let (sibOffsets, sibTargets, endPos) ← readCSR bytes posAfterRev nodeCount "siblings"

  -- 7. Reject unexpected trailing bytes
  if endPos != bytes.size then
    throw s!"unexpected trailing data: parsed {endPos} bytes of {bytes.size}"

  return ({
    scopes
    modules
    moduleImports
    names
    nameToId
    nodeMod
    nodeFlags
    nodeRange
    revOffsets
    revTargets
    sibOffsets
    sibTargets
  } : IndexedSnapshot)

/-- Persist an `IndexedSnapshot` to disk in binary `LGSN` v1 format. -/
public def IndexedSnapshot.save (snap : IndexedSnapshot) (path : System.FilePath) : IO Unit := do
  IO.FS.writeBinFile path snap.toBytes

/-- Load an `IndexedSnapshot` from disk, throwing an `IO.userError` on format errors. -/
public def IndexedSnapshot.load (path : System.FilePath) : IO IndexedSnapshot := do
  let bytes ← IO.FS.readBinFile path
  match IndexedSnapshot.fromBytes bytes with
  | .ok snap   => return snap
  | .error msg => throw (IO.userError s!"Failed to load LeanGraph snapshot '{path}': {msg}")

/-! ### Zero-Environment `UInt32`-Indexed Queries -/

/--
Breadth-first traversal starting from `seeds` following reverse dependency edges
(`revOffsets`/`revTargets`) and command-sibling edges (`sibOffsets`/`sibTargets`).

Returns visited nodes in BFS discovery order as `(nodeId, depth, parentInfo?)`:
- Each valid seed receives `(seed, 0, none)`.
- Each discovered node `v` receives `(v, depth, some (parent, isSiblingEdge))`,
  where `isSiblingEdge = false` indicates a reverse use edge (`use:<parent>`) and
  `isSiblingEdge = true` indicates a command-sibling edge (`command:<parent>`).
- Reverse edges of each frontier node are expanded before its sibling edges,
  matching `Query.bfs` over `rev ++ siblings`.
-/
public def IndexedSnapshot.bfsReverseWithSiblings (snap : IndexedSnapshot)
    (seeds : Array UInt32) : Array (UInt32 × Nat × Option (UInt32 × Bool)) := Id.run do
  let n := snap.names.size
  let mut visited : Array Bool := Array.replicate n false
  let mut result : Array (UInt32 × Nat × Option (UInt32 × Bool)) := #[]
  let mut frontier : Array UInt32 := #[]
  for s in seeds do
    let idx := s.toNat
    if h : idx < visited.size then
      if !visited[idx] then
        visited := visited.set idx true
        result := result.push (s, 0, none)
        frontier := frontier.push s

  let mut depth : Nat := 0
  while !frontier.isEmpty do
    let nextDepth := depth + 1
    let mut nextFrontier : Array UInt32 := #[]
    for u in frontier do
      let uIdx := u.toNat
      -- 1. Reverse dependency edges (isSiblingEdge := false)
      if hOff : uIdx + 1 < snap.revOffsets.size then
        let rLo := snap.revOffsets[uIdx].toNat
        let rHi := min snap.revOffsets[uIdx + 1].toNat snap.revTargets.size
        for hI : i in rLo...rHi do
          have hTgt : i < snap.revTargets.size :=
            Nat.lt_of_lt_of_le (Std.Rco.mem_iff.mp hI).2 (Nat.min_le_right _ _)
          let v := snap.revTargets[i]
          let vIdx := v.toNat
          if hV : vIdx < visited.size then
            if !visited[vIdx] then
              visited := visited.set vIdx true
              result := result.push (v, nextDepth, some (u, false))
              nextFrontier := nextFrontier.push v
      -- 2. Command-sibling edges (isSiblingEdge := true)
      if hOff : uIdx + 1 < snap.sibOffsets.size then
        let sLo := snap.sibOffsets[uIdx].toNat
        let sHi := min snap.sibOffsets[uIdx + 1].toNat snap.sibTargets.size
        for hI : i in sLo...sHi do
          have hTgt : i < snap.sibTargets.size :=
            Nat.lt_of_lt_of_le (Std.Rco.mem_iff.mp hI).2 (Nat.min_le_right _ _)
          let v := snap.sibTargets[i]
          let vIdx := v.toNat
          if hV : vIdx < visited.size then
            if !visited[vIdx] then
              visited := visited.set vIdx true
              result := result.push (v, nextDepth, some (u, true))
              nextFrontier := nextFrontier.push v
    frontier := nextFrontier
    depth := nextDepth
  return result

/--
Compute the in-scope reverse import closure of `touchedMods` (module indices
into `snap.modules`), returned in topological import order.
-/
public def IndexedSnapshot.affectedModules (snap : IndexedSnapshot)
    (touchedMods : Array UInt32) : Array Name := Id.run do
  let m := snap.modules.size
  let mut affected : Array Bool := Array.replicate m false
  for idx in touchedMods do
    let i := idx.toNat
    if h : i < affected.size then
      affected := affected.set i true
  let mut result : Array Name := #[]
  for hMod : i in 0...m do
    let mut isAff := affected.getD i false
    if !isAff then
      let imps := snap.moduleImports.getD i #[]
      for imp in imps do
        if affected.getD imp.toNat false then
          isAff := true
          break
    if isAff then
      if hA : i < affected.size then
        affected := affected.set i true
      let mod := snap.modules[i]
      if snap.isModuleInScope mod then
        result := result.push mod
  return result

private def stripComponentGuillemets (s : String) : String :=
  if s.startsWith "«" && s.endsWith "»" then
    let bytes := s.toUTF8
    if bytes.size >= 4 then
      (String.fromUTF8? (bytes.extract 2 (bytes.size - 2))).getD s
    else
      s
  else
    s

private def stripNameGuillemets : Name → Name
  | .anonymous => .anonymous
  | .str p s   => .str (stripNameGuillemets p) (stripComponentGuillemets s)
  | .num p k   => .num (stripNameGuillemets p) k

private def resolveUserNameCore (snap : IndexedSnapshot) (user : Name)
    (mod? : Option Name) : Array UInt32 := Id.run do
  -- 1. Exact match
  if let some id := snap.nameToId[user]? then
    return #[id]
  -- 2. Direct `_private.<mod>.0.<user>` match when module hint is supplied
  if let some mod := mod? then
    let cand := mkPrivateNameCore mod user
    if let some id := snap.nameToId[cand]? then
      return #[id]
  -- 3. Fallback scan across all private nodes matching `privateToUserName`
  let modIdx? : Option UInt32 := mod?.bind snap.moduleIdxOf?
  let mut inMod : Array UInt32 := #[]
  let mut other : Array UInt32 := #[]
  for h : i in 0...snap.names.size do
    let flags := snap.nodeFlags.getD i 0
    if (flags &&& flagPrivate) != 0 then
      let n := snap.names[i]
      if privateToUserName n == user then
        let id := i.toUInt32
        match modIdx? with
        | some mIdx =>
          if snap.nodeMod.getD i noModule == mIdx then
            inMod := inMod.push id
          else
            other := other.push id
        | none =>
          other := other.push id
  if !inMod.isEmpty then inMod else other

/--
Resolve a user-facing `Name` to dense node IDs in `snap` without an `Environment`:
1. Exact lookup in `snap.nameToId`.
2. When `mod? = some mod`, direct `_private.<mod>.0.<user>` lookup.
3. Fallback across all `flagPrivate` nodes whose `privateToUserName` equals `user`
   (preferring nodes in `mod?` when supplied).
4. If still unresolved and `user` contains `«»`-quoted string components, retry
   after stripping outer guillemets.
-/
public def IndexedSnapshot.resolveUserName (snap : IndexedSnapshot)
    (user : Name) (mod? : Option Name := none) : Array UInt32 :=
  let res := resolveUserNameCore snap user mod?
  if !res.isEmpty then
    res
  else
    let unquoted := stripNameGuillemets user
    if unquoted != user then
      resolveUserNameCore snap unquoted mod?
    else
      #[]

end LeanGraph.Snapshot
