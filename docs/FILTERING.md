# Filtering Guide

`--mode unified` defaults to the **raw, unfiltered kernel dependency graph** (every constant in scope, exact `getUsedConstants` edges). Pass `--readable` to derive the filtered, human-facing view with semantic overlays (structure inheritance, field composition, and docstring references).

## Raw Mode (Default)

```bash
lake exe graph --to Mathlib --mode unified output.ndjson
```

~321k declarations, ~8.4M edges in Mathlib4. Faithful kernel dependency graph: every constant in scope with its exact signature and value `getUsedConstants` edges, no filtering, no expand-through, and no semantic overlays. Ideal for downstream tooling (e.g., proof carving, dependency snapshots via `--snapshot-out`).

## Readable Mode (`--readable`)

```bash
lake exe graph --to Mathlib --mode unified --readable output.dot
```

~46k declarations, ~1.1M edges. Applies the doc-gen4-aligned inclusion filter, expands proof/value edges through compiler-generated wrappers, and attaches structure `extends`, `field`, and docstring `docref` overlays.

Filters out:
- Auto-generated compiler artifacts (`eq_N`, `proof_N`, `match_N`, declarations without distinct source ranges)
- Internal details (`_`-prefixed user names, checked after `privateToUserName` so `module`-private user declarations are preserved)
- Kernel auxiliaries (auxiliary recursors, `noConfusion`, raw `.recInfo` recursors, matchers)
- Structure projection functions and structural parent coercions (`A.toB`)

Pass `--readable --include-aux` to attach the semantic overlays while bypassing the declaration filter.

## Quick Comparison

|              | Readable (`--readable`) | Raw (Default) / `--readable --include-aux` |
|--------------|-------------------------|--------------------------------------------|
| **Nodes**    | ~46k                    | ~321k                                      |
| **Edges**    | ~1.1M                   | ~8.4M                                      |
| **Overlays** | `extends`, `field`, `docref` | None in raw; included with `--readable --include-aux` |
| **Use for**  | Analysis, visualization | Carving, snapshots, full kernel audits     |

---

## The Inclusion Filter (`shouldIncludeConstant`)

When filtering is active (`--readable` without `--include-aux`, or `--mode type-deps` / `proof-deps` / `structures`), a declaration is included when all of these hold:

1. **Not blacklisted (`LeanGraph.Origin.isBlackListedDecl`)**:
   - Not an internal detail (`(privateToUserName name).isInternalDetail`) — note `privateToUserName` is applied first so non-`public` declarations in Lean 4 `module` files are not silently dropped.
   - Not an auxiliary recursor (`isAuxRecursor`), `noConfusion` lemma (`isNoConfusion`), or raw kernel recursor (`isRecCore`).
   - Not a match-compiler matcher (`isMatcherCore`).
2. **Has a distinct source range (`isExplicitAPI`)**: has persisted declaration ranges whose selection position differs from its parent prefix's position.
3. **Not structural plumbing**: neither a structure projection function (`isProjectionFn`, e.g. `Mul.mul`) nor an auto-generated or class parent coercion (`isStructureParentAccessor`, e.g. `A.toB`).

Typeclass instances (named and anonymous) and tactic/macro/parser infrastructure are **kept** as nodes and tagged with `is_instance` and `is_tactic_object` (structural check in `LeanGraph.Origin.isTacticObject`) so downstream consumers can filter on those flags.

## Expansion in Proof Dependencies

When building filtered proof/value dependency edges, if a dependency is excluded (e.g., an equation lemma or match block), `applyFiltering` expands through its value body to surface real mathematical dependencies while stopping at projection functions, parent accessors, and anonymous instances.

## Edge Types

| Kind        | Description |
|-------------|-------------|
| `extends`   | Structure/class inheritance (`A extends B`, overlay) |
| `field`     | Composition via field/parameter types (overlay) |
| `sig`       | Type appearing in a declaration's signature (with position/binder/role/via_proj metadata) |
| `proof`     | Theorem invoking another constant in its proof body |
| `def`       | Non-theorem constant invoking another constant in its value body |
| `docref`    | Backtick reference (`` `Name ``) in a docstring (overlay) |

All modes preserve edge-type distinctions (`--edge-types` filters which kinds are emitted in DOT/NDJSON).

## Examples

**Readable graph with only proof and signature deps:**
```bash
lake exe graph --to Mathlib --mode unified --readable --edge-types proof,sig output.dot
```

**Raw kernel graph as NDJSON:**
```bash
lake exe graph --to Mathlib --mode unified output.ndjson
```

**Compact binary snapshot (`LGSN` v1):**
```bash
lake exe graph --to Mathlib --snapshot-out mathlib.graph.bin --snapshot-scope Mathlib
```
