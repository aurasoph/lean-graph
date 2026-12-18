# Mathlib Dependency Analysis via Lean Metaprogramming

Extracts the complete dependency structure of Mathlib by walking Lean's compiled kernel environment. You get a queryable graph where each node is a documented declaration and edges represent 6 kinds of dependencies: inheritance, fields, type signatures, proof invocations, definitions, and docstring references.

## Interactive Web Explorer

**[Explore online →](https://aurasoph.github.io/lean-graph/)**

| Graph | Nodes | Edges | Available |
|-------|-------|-------|-----------|
| **Structures** | ~3.2K | ~9.1K | ✅ Online |
| **Imports** | ~10K | ~27K | ✅ Online |
| **Unified** | ~46K | ~1.1M | ✅ Local (> 2.8 GB) |

## How It Works

Instead of parsing source text, this runs as a **Lean metaprogram inside the `CoreM` monad** and directly inspects Lean's compiled kernel environment. 

It walks `Lean.Environment.constants` to find all declarations, inspects their metadata (via `ConstantInfo` variants like `.thmInfo`, `.defnInfo`, `.inductInfo`), and extracts dependencies by reading proof bodies and definitions with `Expr.getUsedConstants`. Type signatures get walked for transitive type dependencies. Structure inheritance and field composition come from `Meta.getStructureInfo?` and `isClass`. Docstrings are parsed for backtick references.

Finally, it applies the same doc-gen4 filter that governs the Mathlib docs — so the graph and documentation stay in perfect 1:1 correspondence. Result: a queryable graph where edges capture 6 kinds of semantic relationships.

## The Unified Graph

Combines all 6 edge types into one queryable database:

| Edge Type | Meaning |
|-----------|---------|
| `extends` | Structure inheritance |
| `field` | Field composition |
| `sig` | Type signatures |
| `proof` | Proof invocations |
| `def` | Definition invocations |
| `docref` | Docstring references |

By default, `--mode unified` emits the **raw, unfiltered kernel dependency graph** (~321k declarations in Mathlib4, matching `getUsedConstants`). Pass `--readable` for the filtered, human-written view (~46k declarations, adding structure/field/docref overlays), or `--readable --include-aux` to keep overlays while bypassing declaration filtering.

### Node schema (NDJSON)

Each line of the NDJSON file is one JSON object:

```json
{
  "name":        "Finset.sum",
  "decl_type":   "def",
  "module":      "Mathlib.Algebra.BigOperators.Group.Finset",
  "in_degree":   4201,
  "is_instance": false,
  "is_tactic_object": false,
  "docstring":   "The sum of `f x` as `x` ranges over `s`.",
  "edges":       [ ... ]
}
```

| Field | Type | Description |
|-------|------|-------------|
| `name` | string | Fully qualified Lean declaration name |
| `decl_type` | string | `def`, `thm`, `inst`, `axiom`, `opaque`, `ind`, `ctor`, `quot`, `rec`, `struct`, `class`, `other` |
| `module` | string | Lean module the declaration is defined in |
| `in_degree` | int | Number of other declarations that reference this one |
| `is_instance` | bool | Whether the declaration is a registered typeclass instance |
| `is_tactic_object` | bool | Whether the declaration is tactic/elaborator/macro/parser infrastructure |
| `docstring` | string | Docstring text, or empty string |
| `edges` | array | Outgoing dependency edges (see below) |

### Edge schema

Each entry in the `edges` array:

```json
{
  "target":   "Finset",
  "kind":     "sig",
  "position": "hyp",
  "binder":   "explicit",
  "role":     "fn",
  "via_proj": false
}
```

| Field | Present on | Values | Description |
|-------|-----------|--------|-------------|
| `target` | all | string | Name of the dependency |
| `kind` | all | `sig` `proof` `def` `extends` `field` `docref` | Relationship type |
| `position` | `sig` | `hyp` `conclusion` | Whether the dep appears in a hypothesis or the return type |
| `binder` | `sig`/`hyp` | `explicit` `implicit` `inst` `strict` | How the argument is bound |
| `role` | `sig` | `fn` `arg` | Whether the dep is in function or argument position |
| `via_proj` | `sig` | bool | Whether the dep is accessed via a field projection |

See [FILTERING.md](docs/FILTERING.md) for detailed guidance on which mode to use.

## Regenerating the Unified Graph

To rebuild the graph against a fresh Mathlib4 checkout:

### 1. Set up the dependency

From inside a fully-built Mathlib4 repository:

```bash
cd /path/to/mathlib4

# Add this repo as a local dependency
cat >> lakefile.lean << 'EOF'
require leanGraph from "/path/to/lean-graph"
EOF

# Build the library
lake build LeanGraph
```

### 2. Generate the graph

```bash
lake exe graph --mode unified --to Mathlib /path/to/lean-graph/output/unified_graph.dot
```

This produces:
- `unified_graph.dot` — graph edges with semantic labels
- `unified_graph_nodes.csv` — node metadata (name, declaration type, module)

### 3. Convert to SQLite

```bash
cd /path/to/lean-graph

python3 docs/convert_unified.py \
  output/unified_graph.dot \
  output/unified_graph_nodes.csv \
  docs/data/unified.db
```

### 4. Browse locally

```bash
python3 -m http.server 8000 --directory docs/
# Open http://localhost:8000
```

**Optional: Include specific edge types only**

```bash
lake exe graph --mode unified --edge-types proof,sig,extends --to Mathlib output.dot
```

## Other graph formats

The tool also outputs module-level aggregations and import-only graphs:

```bash
# Module architecture (file-level dependencies)
lake exe graph --mode unified --aggregate module mathlib_modules.csv

# Import structure (file imports only)
lake exe graph --to Mathlib mathlib_imports.dot

# Fine-grained structures (inheritance and composition)
lake exe graph --mode structures --to Mathlib mathlib_structures.dot
```

For data analysis, use NDJSON format:

```bash
lake exe graph --mode unified --to Mathlib output.ndjson
```

See [FILTERING.md](docs/FILTERING.md) and `lake exe graph --help` for all options.

## Binary snapshot export (`--snapshot-out`)

`lake exe graph` can write a compact binary `IndexedSnapshot` (`LGSN` v1 format) of
the whole raw kernel graph. Downstream tools can then run reverse-dependency queries
without importing Mathlib again:

```bash
# Write the snapshot and print its SnapshotStats
lake exe graph --to Mathlib --snapshot-out mathlib_graph.bin

# Same, but store explicit editable scopes (used by `affectedModules`)
lake exe graph --to MyProject --snapshot-out graph.bin --snapshot-scope MyProject

# `--mode snapshot` is shorthand for `--snapshot-out leangraph_snapshot.bin`
lake exe graph --to Mathlib --mode snapshot
```

The snapshot is built from `buildRawKernelGraph env { withSigMeta := false, withKernelAux := true }`
plus `collectOrigins`. Scopes default to the root of the first `--to` module (e.g. `Mathlib`).
Snapshot export runs on its own: any other output files given on the command line are ignored.
On success it prints a line like:

```
Snapshot stats: nodes=… modules=… revEdges=… sibEdges=… userWritten=… private=…
```

## Library API

`public import LeanGraph` re-exports everything below. The library is `module`-clean,
so downstream `module` files don't need `import all`.

### Raw kernel graph — `LeanGraph.Graph.Unified` (namespace `LeanGraph.Unified`)

- `buildRawKernelGraph (env) (cfg : RawGraphConfig := {}) : UnifiedGraph` is a pure builder
  (no `CoreM`) that walks `env.constants` once. Its nodes are constants; its edges are
  `getUsedConstants` over each constant's type (signature edges) and value (proof/def edges).
  `RawGraphConfig` fields:
  `moduleFilter : Option (Name → Bool)`, `withDocstrings`, `withSigMeta` (per-edge
  `SigEdgeMeta`, or names only when `false`), `withKernelAux` (inductive ctors/`all` and
  recursor rules), `verbose`.
- `buildModuleRawGraph (env) (modName) (cfg := {}) : UnifiedGraph` extracts a single module.
  It returns the same graph as `buildRawKernelGraph env { cfg with moduleFilter := some (· == modName) }`.
  For imported modules it only visits `env.header.moduleData[idx].constNames`, so the cost
  is `O(|module|)` instead of `O(|env|)`. Any `cfg.moduleFilter` you pass is overridden.
- `rawUnifiedGraphWith` / `rawUnifiedGraph` / `unifiedGraph` are the `CoreM` builders. The
  last one gives the filtered, readable view used by `--mode unified --readable`.
- `classifyDeclarationType env name : DeclarationType`.

### Declaration origins — `LeanGraph.Graph.Origin` (namespace `LeanGraph.Origin`)

- `DeclRange` is a 16-byte source span. `DeclRange.ofRanges` converts from `DeclarationRanges`.
- `DeclOrigin` holds `UInt16` flag bits (`flagGenerated`, `flagUserWritten`, `flagPrivate`,
  `flagInstance`, `flagProjection`, `flagMeta`, `flagTacticOrSyntax`, `flagEqnThm`, `flagReserved`)
  plus an optional `DeclRange` and the structure's projections.
- `collectOrigin` / `collectOriginWith` / `collectOrigins` extract origins with no `Json`
  and no `CoreM`. They handle private names.
- `findDeclRangesCore?` looks up ranges at both the `.exported` and `.server` levels.
- Shared blacklist used by every LeanGraph filter: `isKernelAuxDecl` (aux recursors,
  `noConfusion`, `rec`) and `isBlackListedDecl`. The second one adds internal-detail names and
  matchers. It checks internal-detail names only after `privateToUserName`, so non-`public`
  declarations in `module` files are kept.
- Structural tactic/syntax detection: `buildElabDeclSet`, `isTacticObject`,
  `returnsElabMonad`, `isSyntaxDescr`.

### Graph queries — `LeanGraph.Graph.Query` (namespace `LeanGraph.Query`)

- `buildReverseIndex g (includeOverlays := false)` maps each dependency to its users.
- `bfs seeds next (maxDepth?)` is a breadth-first search that returns `(name, depth, parent?)`,
  attributing each node to its shallowest parent.
- `bfsTagged seeds primary secondary (maxDepth?)` traverses two edge functions without allocating
  concatenated neighbor arrays, returning `(name, depth, Option (parent × isSecondary))`.
- `commandSiblings` / `commandSiblingsFromEnv` group declarations that come from the same
  source command (`@[to_additive]` twins, `where` helpers, inductive + ctors).
- `affectedModules env seeds inScope` gives the reverse import closure in topological order.
- `resolveUserName` / `buildPrivateNameIndex` / `resolveUserNameWith` look up names
  while handling `private` declarations.

### Binary snapshots — `LeanGraph.Graph.Snapshot` (namespace `LeanGraph.Snapshot`)

`IndexedSnapshot` is a dense, `UInt32`-indexed graph. It stores the module DAG,
per-node module/flags/range, and CSR arrays for reverse dependencies and command siblings.

- `IndexedSnapshot.build env graph origins scopes` (or `IndexedSnapshot.buildWith` when
  `revMap` and `sibMap` are already computed), then `save path` / `load path`
  (or `toBytes` / `fromBytes`). The binary format is versioned (`LGSN` v1), and `fromBytes`
  rejects corrupt input with an error instead of panicking.
- Snapshot identity & validation: `fnv1a64`, `IndexedSnapshot.moduleFingerprint` (deterministic
  64-bit FNV-1a hash of `scopes` and `modules`), and `IndexedSnapshot.validateForPlan`.
- Queries that need no `Environment`: `bfsReverseWithSiblings`, `affectedModules`,
  `resolveUserName` (handles private names and `«»` quoting), `revNeighbors`, `sibNeighbors`,
  `moduleOf?`, `moduleIdxOf?`.
- `IndexedSnapshot.withOverlayEdges snap extraRevEdges` merges external, source-only edges
  into the reverse CSR. Examples are Jixia/InfoTree `simp` lemma uses, `attribute`, `open`, and
  `notation`. Each pair `(dep, src)` adds the reverse edge `dep → src` ("`src` uses `dep`").
  - Unknown names and self-loops are ignored.
  - Edges that already exist, or appear twice in the input, are added only once.
  - Existing edges keep their order.
  - The result is an ordinary snapshot: it round-trips through `toBytes`/`fromBytes` with no
    format change. After serialization, overlay edges can't be told apart from kernel edges.

  ```lean
  let snap ← IndexedSnapshot.load "mathlib_graph.bin"
  let snap := snap.withOverlayEdges #[(`Foo.simpLemma, `Bar.thmUsingSimp)]
  let ids := snap.resolveUserName `Foo.simpLemma
  let affected := snap.bfsReverseWithSiblings ids
  ```
- `IndexedSnapshot.stats : SnapshotStats` returns `nodeCount`, `moduleCount`, `revEdgeCount`,
  `sibEdgeCount`, `userWrittenCount`, and `privateCount`. `SnapshotStats` also has `render`
  and a `ToString` instance.

## Testing

```bash
lake test
```

## License

Graphs are derived from [Mathlib4](https://github.com/leanprover-community/mathlib4) (Apache 2.0).
Tool source is Apache 2.0.
