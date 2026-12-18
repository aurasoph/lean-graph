/-
Copyright (c) 2024 LeanGraph Contributors. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanGraph Contributors
-/
module

public import Lean.Environment
public import Lean.CoreM
public import LeanGraph.Types
public import LeanGraph.Graph.FilterCommon
public import LeanGraph.Lean.Environment
public import LeanGraph.Graph.Origin
import Lean.Data.NameMap.Basic
import Lean.Structure
import Lean.Class
import Lean.DocString
import Lean.DocString.Extension
import Lean.Meta.Instances
import LeanGraph.Graph.Structures
import LeanGraph.Graph.TypeDeps
import LeanGraph.Graph.ProofDeps
import LeanGraph.Graph.TransitiveClosure

open Lean
open LeanGraph.Types
open LeanGraph.Origin

/-!
# Unified Dependency Graph

The primary object is `rawUnifiedGraph`: the faithful, unfiltered kernel
dependency graph. Its nodes are every constant in scope and its edges are exactly
`getUsedConstants` over each constant's type (signature edges) and value
(proof/def edges) — no filtering, no expand-through, matching the dependency
discipline of `lean4export`.

`unifiedGraph` is a derived *readable* view: it applies the inclusion filter and
edge expand-through as a post-pass over the raw graph, and layers on the
semantic overlays that are not kernel dependencies — structure inheritance /
fields and docstring backtick references.

Edge Types:
1. **extends**: Structure inheritance (overlay)
2. **field**: Field/parameter reference (overlay)
3. **signatureType**: Type appearing in signature
4. **proofCall**: Theorem/lemma invocation
5. **defCall**: Definition invocation
6. **docRef**: Backtick reference in docstring (`` `Name ``) (overlay)
-/

namespace LeanGraph.Unified

/-- Classify a constant's declaration type -/
public def classifyDeclarationType (env : Environment) (name : Name) : DeclarationType :=
  match env.find? name with
  | none => .other
  | some info =>
    if Lean.isClass env name then .class
    else if let some _ := Lean.getStructureInfo? env name then .structure
    else if Lean.isStructure env name then .structure
    else if Lean.Meta.isInstanceCore env name then .instance
    else match info with
      | .thmInfo _               => .theorem
      | .defnInfo _              => .definition
      | .quotInfo _              => .quotient
      | .opaqueInfo _            => .opaque
      | .axiomInfo _             => .axiom
      | .inductInfo _            => .inductive
      | .ctorInfo _              => .constructor
      | .recInfo _               => .recursor

def nodesFromMap (graph : NameMap (Array Name)) : NameSet :=
  graph.foldl (fun acc name deps =>
    let acc := acc.insert name
    deps.foldl (fun acc dep => acc.insert dep) acc
  ) ∅

def nodesFromSigMap (graph : NameMap (Array (Name × SigEdgeMeta))) : NameSet :=
  graph.foldl (fun acc name deps =>
    let acc := acc.insert name
    deps.foldl (fun acc (dep, _) => acc.insert dep) acc
  ) ∅

/-!
## Docstring backtick reference extraction

Parses docstrings for `` `Name `` patterns where `Name` is a valid Lean identifier
(letters, digits, `.`, `_`, `'`). Double-backtick code spans (`` ``code`` ``) are
skipped. References are validated against the environment and filtered to
declarations that pass the standard inclusion check.
-/

private def isDocNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '.' || c == '_' || c == '\''

private def skipCodeSpan : List Char → List Char
  | '`' :: '`' :: rest => rest
  | [] => []
  | _ :: rest => skipCodeSpan rest

private def collectName : List Char → String → String × List Char
  | [], s => (s, [])
  | c :: rest, s =>
    if isDocNameChar c then collectName rest (s.push c) else (s, c :: rest)

/-- Extract all `` `Name `` backtick references from a docstring. -/
private def extractDocRefNames (docstring : String) : Array String :=
  let rec go : List Char → Array String → Array String
    | [], acc => acc
    | '`' :: '`' :: rest, acc => go (skipCodeSpan rest) acc
    | '`' :: c :: rest, acc =>
      if c.isAlpha || c == '_' then
        let (name, rest') := collectName (c :: rest) ""
        go rest' (if name.isEmpty then acc else acc.push name)
      else
        go (c :: rest) acc
    | _ :: rest, acc => go rest acc
  partial_fixpoint
  go docstring.toList #[]

private def stringToName (s : String) : Name :=
  if s.isEmpty then .anonymous
  else s.splitOn "." |>.foldl (fun acc part => .str acc part) .anonymous

/--
Build docref edges: extract all `` `Name `` backtick references from docstrings
that resolve to known, included declarations.
-/
private def buildDocRefEdges (env : Environment) (included : NameSet) :
    CoreM (NameMap (Array Name)) := do
  env.constants.foldM (init := {}) fun docRefEdges name _ => do
    if !included.contains name then return docRefEdges
    if let some docStr ← Lean.findDocString? env name then
      let refStrs := extractDocRefNames docStr
      let mut validRefs : Array Name := #[]
      for refStr in refStrs do
        let refName := stringToName refStr
        if refName != .anonymous && included.contains refName &&
           refName != name && !validRefs.contains refName then
          validRefs := validRefs.push refName
      if !validRefs.isEmpty then
        return docRefEdges.insert name validRefs
    return docRefEdges

/-- Configuration options for building the raw kernel dependency graph. -/
public structure RawGraphConfig where
  /-- Optional predicate selecting which defining modules to include (e.g. scope prefix filter). -/
  moduleFilter   : Option (Name → Bool) := none
  /-- Whether to populate `nodeDocstrings`. -/
  withDocstrings : Bool := false
  /-- Whether to extract full per-edge `SigEdgeMeta` (`rawSigEdges`) vs fast names-only (`rawSigNames`). -/
  withSigMeta    : Bool := true
  /-- Whether to include kernel auxiliary deps for inductives (`ctors`, `all`) and recursors (`rules.rhs`). -/
  withKernelAux  : Bool := false
  /-- Whether to emit progress messages to stderr (used by `rawUnifiedGraphWith`). -/
  verbose        : Bool := false
  deriving Inhabited

private def pureDocString? (env : Environment) (name : Name) : Option String :=
  Lean.docStringExt.find? (level := .exported) env name <|>
    Lean.docStringExt.find? (level := .server) env name

private def sigEdgesFor (cfg : RawGraphConfig) (info : ConstantInfo) :
    Array (Name × SigEdgeMeta) :=
  if cfg.withSigMeta then
    Lean.Environment.rawSigEdges info
  else
    (Lean.Environment.rawSigNames info).map (·, default)

private def valDepsFor (cfg : RawGraphConfig) (env : Environment) (name : Name)
    (info : ConstantInfo) : Array Name :=
  if cfg.withKernelAux then
    Lean.Environment.valueDepsComplete env name info
  else
    Lean.Environment.valueDeps env name info

/-- Empty `UnifiedGraph` used as the fold seed of the raw builders. -/
private def emptyRawGraph : UnifiedGraph := {
  nodes := {}, nodeTypes := {}, nodeModules := {}, nodeDocstrings := {},
  nodeInstances := {}, nodeTacticObjects := {},
  signatureEdges := {}, proofEdges := {}, defEdges := {},
  extendsEdges := {}, fieldEdges := {}, docRefEdges := {}
}

/--
Add a single constant `name : info` (defined in `owner?`) to the raw kernel graph `g`.
Shared by `buildRawKernelGraph` and `buildModuleRawGraph` so both produce
identical nodes, metadata, and edges. Does not consult `cfg.moduleFilter`.
-/
private def addRawConstant (cfg : RawGraphConfig) (env : Environment)
    (elabSet : Std.HashSet Name) (g : UnifiedGraph) (name : Name) (info : ConstantInfo)
    (owner? : Option Name) : UnifiedGraph :=
  let dt := classifyDeclarationType env name
  let nodeDocstrings :=
    if cfg.withDocstrings then
      match pureDocString? env name with
      | some doc => if doc.isEmpty then g.nodeDocstrings else g.nodeDocstrings.insert name doc
      | none => g.nodeDocstrings
    else g.nodeDocstrings
  let nodeInstances :=
    if Lean.Meta.isInstanceCore env name then g.nodeInstances.insert name
    else g.nodeInstances
  let nodeTacticObjects :=
    if isTacticObject elabSet name info then g.nodeTacticObjects.insert name
    else g.nodeTacticObjects
  let sig := sigEdgesFor cfg info
  let signatureEdges :=
    if sig.isEmpty then g.signatureEdges else g.signatureEdges.insert name sig
  let vals := valDepsFor cfg env name info
  let (proofEdges, defEdges) :=
    if vals.isEmpty then (g.proofEdges, g.defEdges)
    else if dt == .theorem then (g.proofEdges.insert name vals, g.defEdges)
    else (g.proofEdges, g.defEdges.insert name vals)
  { g with
    nodes := g.nodes.insert name
    nodeTypes := g.nodeTypes.insert name dt
    nodeModules := g.nodeModules.insert name (owner?.getD .anonymous)
    nodeDocstrings
    nodeInstances
    nodeTacticObjects
    signatureEdges
    proofEdges
    defEdges
  }

/--
Pure, configurable builder for the raw kernel dependency graph.

Walks `env.constants` via `fold` (zero `toList` materialization, no `CoreM` / `IO`),
optionally scoped to modules matching `cfg.moduleFilter`. Tags instances and
structural tactic/syntax objects (`nodeTacticObjects`).

To extract a single imported module in `O(|module|)` instead of `O(|env|)`,
use `buildModuleRawGraph`.
-/
public def buildRawKernelGraph (env : Environment) (cfg : RawGraphConfig := {}) : UnifiedGraph :=
  let elabSet := buildElabDeclSet env
  env.constants.fold (init := emptyRawGraph) fun g name info =>
    let owner? := env.moduleOf? name
    let includeMod := match cfg.moduleFilter with
      | none => true
      | some pred => match owner? with
        | some mod => pred mod
        | none => false
    if !includeMod then g
    else addRawConstant cfg env elabSet g name info owner?

/--
Per-module incremental extraction: build the raw kernel graph of the single
module `modName`.

Equivalent to `buildRawKernelGraph env { cfg with moduleFilter := some (· == modName) }`
(any `cfg.moduleFilter` is overridden). When `modName` is an imported module
(`env.header.moduleNames.findIdx? (· == modName) = some idx`), only the
constants listed in `env.header.moduleData[idx].constNames` are visited, giving
`O(|module|)` graph extraction instead of a scan over every constant in the
environment. For the main module (or an unknown module) it falls back to the
filtered full fold.

Note: `buildElabDeclSet` (the elaborator-attribute index used for tactic-object
tagging) is still computed once from the environment's attribute states.
-/
public def buildModuleRawGraph (env : Environment) (modName : Name)
    (cfg : RawGraphConfig := {}) : UnifiedGraph :=
  let cfg := { cfg with moduleFilter := some (· == modName) }
  let modData? : Option ModuleData :=
    (env.header.moduleNames.findIdx? (· == modName)).bind fun idx =>
      env.header.moduleData[idx]?
  match modData? with
  | none => buildRawKernelGraph env cfg
  | some modData =>
    let elabSet := buildElabDeclSet env
    modData.constNames.foldl (init := emptyRawGraph) fun g name =>
      match env.find? name with
      | none => g
      | some info =>
        -- Guard against any constant whose owner disagrees with the module table,
        -- so the result is exactly the `moduleFilter := some (· == modName)` graph.
        let owner? := env.moduleOf? name
        if owner? == some modName then addRawConstant cfg env elabSet g name info owner?
        else g

/--
Build the raw, unfiltered kernel dependency graph in `CoreM` with configurable options.
Uses `Lean.findDocString?` when `cfg.withDocstrings` is `true` so builtin and
extension docstrings are also resolved.
-/
public def rawUnifiedGraphWith (env : Environment) (cfg : RawGraphConfig := {}) :
    CoreM UnifiedGraph := do
  if cfg.verbose then
    IO.eprintln "[Raw] Building raw kernel dependency graph..."
  let elabSet := buildElabDeclSet env
  let init : UnifiedGraph := {
    nodes := {}, nodeTypes := {}, nodeModules := {}, nodeDocstrings := {},
    nodeInstances := {}, nodeTacticObjects := {},
    signatureEdges := {}, proofEdges := {}, defEdges := {},
    extendsEdges := {}, fieldEdges := {}, docRefEdges := {}
  }
  let (g, _) ← env.constants.foldM (init := (init, 0)) fun (g, processed) name info => do
    let owner? := env.moduleOf? name
    let includeMod := match cfg.moduleFilter with
      | none => true
      | some pred => match owner? with
        | some mod => pred mod
        | none => false
    if !includeMod then
      return (g, processed)
    let processed := processed + 1
    if cfg.verbose && processed % 20000 == 0 then
      IO.eprintln s!"[Raw] Processing constant {processed}: {name}"
    let dt := classifyDeclarationType env name
    let mut nodeDocstrings := g.nodeDocstrings
    if cfg.withDocstrings then
      if let some doc ← Lean.findDocString? env name then
        if !doc.isEmpty then nodeDocstrings := nodeDocstrings.insert name doc
    let nodeInstances :=
      if Lean.Meta.isInstanceCore env name then g.nodeInstances.insert name
      else g.nodeInstances
    let nodeTacticObjects :=
      if isTacticObject elabSet name info then g.nodeTacticObjects.insert name
      else g.nodeTacticObjects
    let sig := sigEdgesFor cfg info
    let signatureEdges :=
      if sig.isEmpty then g.signatureEdges else g.signatureEdges.insert name sig
    let vals := valDepsFor cfg env name info
    let (proofEdges, defEdges) :=
      if vals.isEmpty then (g.proofEdges, g.defEdges)
      else if dt == .theorem then (g.proofEdges.insert name vals, g.defEdges)
      else (g.proofEdges, g.defEdges.insert name vals)
    return ({ g with
      nodes := g.nodes.insert name
      nodeTypes := g.nodeTypes.insert name dt
      nodeModules := g.nodeModules.insert name (owner?.getD .anonymous)
      nodeDocstrings
      nodeInstances
      nodeTacticObjects
      signatureEdges
      proofEdges
      defEdges
    }, processed)
  return g

/--
Build the raw, unfiltered kernel dependency graph — the primary graph object.

Nodes are every constant in scope. Signature edges are `getUsedConstants` over
each constant's type (with per-edge metadata); proof edges (for theorems) and def
edges (for everything else with a value) are `getUsedConstants` over its value.
No filtering, no expand-through, no parent-redirect. Structure/field/docref
overlays are left empty — they are not kernel dependencies (see `unifiedGraph`).
-/
public def rawUnifiedGraph (env : Environment) : CoreM UnifiedGraph :=
  rawUnifiedGraphWith env { withDocstrings := true, verbose := true }

/--
Derive the readable (filtered) view from the raw graph.

The inclusion filter is applied as a post-pass: signature edges are filtered and
parent-redirected, proof/def edges are run through the expand-through closure, and
the structure/field/docref overlays are attached. Node metadata is read back from
the raw graph.
-/
public def UnifiedGraph.readableView (env : Environment) (raw : UnifiedGraph)
    (includeAll : Bool := false) : CoreM UnifiedGraph := do
  -- Inclusion sets: the filter predicate, computed once.
  let (included, proofIncluded) := env.constants.fold (init := (({} : NameSet), ({} : NameSet)))
    fun (inc, pInc) name _ =>
      let inc := if Lean.Environment.shouldIncludeConstant env name includeAll
                 then inc.insert name else inc
      let pInc := if Lean.Environment.shouldIncludeConstantInProofDeps env name includeAll
                  then pInc.insert name else pInc
      (inc, pInc)

  -- Kernel edges: filter the raw signature and value edges.
  IO.eprintln "[Unified] Filtering signature edges..."
  let signatureEdges : NameMap (Array (Name × SigEdgeMeta)) :=
    included.foldl (init := {}) fun acc name =>
      let rawSig := raw.signatureEdges.find? name |>.getD #[]
      acc.insert name (Lean.Environment.filterSigEdges env rawSig includeAll)

  IO.eprintln "[Unified] Filtering proof and definition edges..."
  let (proofEdges, defEdges) ← env.constants.foldM
    (init := (({} : NameMap (Array Name)), ({} : NameMap (Array Name))))
    fun (proofEdges, defEdges) name info => do
      if !proofIncluded.contains name then return (proofEdges, defEdges)
      match info with
      | .thmInfo _ | .defnInfo _ | .axiomInfo _ =>
        let dt := raw.nodeTypes.find? name |>.getD .other
        let rawVals := (if dt == .theorem then raw.proofEdges.find? name
                        else raw.defEdges.find? name).getD #[]
        let processed ← Lean.Environment.applyTransitiveClosureForProofDeps env rawVals includeAll
        if dt == .theorem then return (proofEdges.insert name processed, defEdges)
        else return (proofEdges, defEdges.insert name processed)
      | _ => return (proofEdges, defEdges)

  -- Overlays that are not part of the raw kernel graph.
  IO.eprintln "[Unified] Analyzing structures..."
  let structures ← env.analyzeStructures includeAll
  IO.eprintln "[Unified] Extracting docstring references..."
  let docRefEdges ← buildDocRefEdges env included

  -- Merge node sets and read metadata back from the raw graph.
  IO.eprintln "[Unified] Merging nodes..."
  let mut allNodes := nodesFromMap structures.extendsEdges
  allNodes := (nodesFromMap structures.fieldEdges).foldl (·.insert ·) allNodes
  allNodes := (nodesFromSigMap signatureEdges).foldl (·.insert ·) allNodes
  allNodes := (nodesFromMap proofEdges).foldl (·.insert ·) allNodes
  allNodes := (nodesFromMap defEdges).foldl (·.insert ·) allNodes
  allNodes := (nodesFromMap docRefEdges).foldl (·.insert ·) allNodes

  let nodeTypes : NameMap DeclarationType := allNodes.foldl (fun acc name =>
    acc.insert name (raw.nodeTypes.find? name |>.getD .other)) {}
  let nodeModules : NameMap Name := allNodes.foldl (fun acc name =>
    acc.insert name (raw.nodeModules.find? name |>.getD .anonymous)) {}
  let (nodeDocstrings, nodeInstances, nodeTacticObjects) :=
    allNodes.foldl (init := (({} : NameMap String), ({} : NameSet), ({} : NameSet)))
      fun (docs, insts, tacs) name =>
      let docs := match raw.nodeDocstrings.find? name with
        | some doc => docs.insert name doc
        | none => docs
      let insts := if raw.nodeInstances.contains name then insts.insert name else insts
      let tacs := if raw.nodeTacticObjects.contains name then tacs.insert name else tacs
      (docs, insts, tacs)

  return {
    nodes := allNodes, nodeTypes, nodeModules, nodeDocstrings, nodeInstances, nodeTacticObjects,
    extendsEdges := structures.extendsEdges, fieldEdges := structures.fieldEdges,
    signatureEdges, proofEdges, defEdges, docRefEdges
  }

/--
The readable (filtered) unified dependency graph: `rawUnifiedGraph` followed by
the inclusion-filter post-pass and semantic overlays. Pass `includeAll := true`
to bypass filtering.
-/
public def unifiedGraph (env : Environment) (includeAll : Bool := false) : CoreM UnifiedGraph := do
  let raw ← rawUnifiedGraph env
  UnifiedGraph.readableView env raw includeAll

public def UnifiedGraph.totalEdgeCount (g : UnifiedGraph) : Nat :=
  let count (m : NameMap (Array Name)) := m.foldl (fun acc _ deps => acc + deps.size) 0
  let countSig (m : NameMap (Array (Name × SigEdgeMeta))) := m.foldl (fun acc _ deps => acc + deps.size) 0
  count g.extendsEdges + count g.fieldEdges + countSig g.signatureEdges +
  count g.proofEdges + count g.defEdges + count g.docRefEdges

public def UnifiedGraph.edgeCountByType (g : UnifiedGraph) (et : EdgeType) : Nat :=
  let count (m : NameMap (Array Name)) := m.foldl (fun acc _ deps => acc + deps.size) 0
  let countSig (m : NameMap (Array (Name × SigEdgeMeta))) := m.foldl (fun acc _ deps => acc + deps.size) 0
  match et with
  | .extends => count g.extendsEdges
  | .field => count g.fieldEdges
  | .signatureType => countSig g.signatureEdges
  | .proofCall => count g.proofEdges
  | .defCall => count g.defEdges
  | .docRef => count g.docRefEdges

end LeanGraph.Unified
