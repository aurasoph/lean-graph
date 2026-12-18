/-
Copyright (c) 2024 LeanGraph Contributors. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanGraph Contributors
-/
module

public import Lean.Data.NameMap.Basic

open Lean

/-!
# Core Type Definitions

Centralized data types for the unified dependency graph system:

- `EdgeType`: categorizes dependency relationships (`extends`, `field`,
  `signatureType`, `proofCall`, `defCall`, `docRef`).
- `DeclarationType`: classifies declaration nodes (`structure`, `class`,
  `instance`, `theorem`, `definition`, `opaque`, `inductive`, `constructor`,
  `quotient`, `recursor`, `axiom`, `other`).
- `SigEdgeMeta`: per-edge metadata for signature dependencies (`SigPosition`,
  `BinderKind`, `AppRole`, `viaProj`).
- `UnifiedGraph`: combines nodes, per-node metadata, and all six edge layers.
-/

public section

namespace LeanGraph.Types

/-- Categorization of dependency edges in a `UnifiedGraph`. -/
inductive EdgeType where
  /-- Structure or typeclass inheritance (`extends`). -/
  | extends
  /-- Structure field or constructor parameter composition. -/
  | field
  /-- Constant occurring in a declaration's type signature. -/
  | signatureType
  /-- Constant invoked in a theorem's proof body. -/
  | proofCall
  /-- Constant invoked in a definition's value body. -/
  | defCall
  /-- Backtick reference in a declaration's docstring. -/
  | docRef
  deriving Inhabited, BEq, DecidableEq, Hashable, Repr

/-- Returns the Graphviz DOT stroke color for `EdgeType`. -/
def EdgeType.color : EdgeType → String
  | .extends       => "blue"
  | .field         => "cyan"
  | .signatureType => "orange"
  | .proofCall     => "green"
  | .defCall       => "lime"
  | .docRef        => "purple"

/-- Returns the Graphviz DOT stroke style (`"solid"`, `"dashed"`, or `"dotted"`). -/
def EdgeType.style : EdgeType → String
  | .extends       => "solid"
  | .field         => "solid"
  | .signatureType => "dashed"
  | .proofCall     => "solid"
  | .defCall       => "solid"
  | .docRef        => "dotted"

/-- Returns the Graphviz DOT pen width for `EdgeType`. -/
def EdgeType.penwidth : EdgeType → Nat
  | .extends       => 3
  | .field         => 2
  | .signatureType => 1
  | .proofCall     => 3
  | .defCall       => 2
  | .docRef        => 1

/-- Returns the short wire label for `EdgeType` (used in DOT/NDJSON exports). -/
def EdgeType.label : EdgeType → String
  | .extends       => "extends"
  | .field         => "field"
  | .signatureType => "sig"
  | .proofCall     => "proof"
  | .defCall       => "def"
  | .docRef        => "docref"

/-- Semantic classification of a Lean declaration node. -/
inductive DeclarationType where
  /-- Structure declaration (`structure`). -/
  | structure
  /-- Typeclass declaration (`class`). -/
  | class
  /-- Typeclass instance (`instance`). -/
  | instance
  /-- Theorem or lemma (`theorem`). -/
  | theorem
  /-- Definition (`def`, `abbrev`). -/
  | definition
  /-- Opaque declaration (`opaque`). -/
  | opaque
  /-- Inductive type (`inductive`). -/
  | inductive
  /-- Inductive constructor. -/
  | constructor
  /-- Quotient primitive (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`). -/
  | quotient
  /-- Inductive recursor (`rec`, `recOn`, etc.). -/
  | recursor
  /-- Axiom (`axiom`). -/
  | axiom
  /-- Unclassified or missing declaration. -/
  | other
  deriving Inhabited, BEq, DecidableEq, Hashable, Repr

/-- Returns the Graphviz DOT node shape for `DeclarationType`. -/
def DeclarationType.shape : DeclarationType → String
  | .structure | .class => "ellipse"
  | .instance | .definition | .opaque | .axiom | .quotient => "box"
  | .theorem => "diamond"
  | .inductive | .constructor | .recursor => "triangle"
  | .other => "ellipse"

/-- Returns the Graphviz DOT hex fill color for `DeclarationType`. -/
def DeclarationType.fillColor : DeclarationType → String
  | .structure   => "#b3d9ff"
  | .class       => "#99ccff"
  | .instance    => "#ffd9b3"
  | .theorem     => "#c1f0c1"
  | .definition  => "#e2f9e2"
  | .opaque      => "#d9d9e8"
  | .inductive   => "#d7b3ff"
  | .constructor => "#edd9ff"
  | .quotient    => "#dcdced"
  | .recursor    => "#e8ccff"
  | .axiom       => "#ffb3b3"
  | .other       => "#e0e0e0"

/-- Returns the short wire label for `DeclarationType` (used in CSV/NDJSON exports). -/
def DeclarationType.label : DeclarationType → String
  | .structure   => "struct"
  | .class       => "class"
  | .instance    => "inst"
  | .theorem     => "thm"
  | .definition  => "def"
  | .opaque      => "opaque"
  | .inductive   => "ind"
  | .constructor => "ctor"
  | .quotient    => "quot"
  | .recursor    => "rec"
  | .axiom       => "axiom"
  | .other       => "other"

/-- Position of a constant occurrence within a declaration's type signature. -/
inductive SigPosition where
  /-- Occurrence inside a hypothesis (binder domain). -/
  | hyp
  /-- Occurrence in the conclusion (codomain). -/
  | conclusion
  deriving Inhabited, BEq, DecidableEq, Hashable, Repr

/-- Whether a constant appears in function head or argument position in an application. -/
inductive AppRole where
  /-- Function head position. -/
  | fn
  /-- Argument position. -/
  | arg
  deriving Inhabited, BEq, DecidableEq, Hashable, Repr

/-- Mirror of `Lean.BinderInfo`, avoiding a `Lean.Expr` import in `LeanGraph.Types`. -/
inductive BinderKind where
  /-- Explicit binder `(x : α)`. -/
  | explicit
  /-- Implicit binder `{x : α}`. -/
  | implicit
  /-- Strict implicit binder `⦃x : α⦄`. -/
  | strictImplicit
  /-- Typeclass instance binder `[C α]`. -/
  | instImplicit
  deriving Inhabited, BEq, DecidableEq, Hashable, Repr

/-- Returns `"hyp"` or `"conclusion"`. -/
def SigPosition.label : SigPosition → String
  | .hyp        => "hyp"
  | .conclusion => "conclusion"

/-- Returns `"fn"` or `"arg"`. -/
def AppRole.label : AppRole → String
  | .fn  => "fn"
  | .arg => "arg"

/-- Returns the short label for `BinderKind`. -/
def BinderKind.label : BinderKind → String
  | .explicit       => "explicit"
  | .implicit       => "implicit"
  | .strictImplicit => "strict"
  | .instImplicit   => "inst"

/-- Per-edge metadata for a signature-level dependency. -/
structure SigEdgeMeta where
  /-- Whether the occurrence is in a hypothesis or the conclusion. -/
  position   : SigPosition
  /-- Binder kind enclosing a hypothesis occurrence. -/
  binderKind : BinderKind
  /-- Application role (function head vs argument). -/
  appRole    : AppRole
  /-- Whether the occurrence was reached through a structure projection. -/
  viaProj    : Bool
  deriving Inhabited, BEq, DecidableEq, Hashable, Repr

/--
Returns a numeric priority for `m` (higher is more informative when merging
multiple occurrences of the same constant in one signature).

Ordering: `conclusion > hyp+explicit > hyp+inst > hyp+implicit > hyp+strict`,
with `fn > arg` at each level; `viaProj` is combined with `||` in `SigEdgeMeta.merge`.
-/
def SigEdgeMeta.priority (m : SigEdgeMeta) : Nat :=
  let roleBonus := match m.appRole with
    | .fn  => 1
    | .arg => 0
  match m.position with
  | .conclusion => 10 + roleBonus
  | .hyp =>
    let bi := match m.binderKind with
      | .explicit       => 6
      | .instImplicit   => 4
      | .implicit       => 2
      | .strictImplicit => 0
    bi + roleBonus

/-- Merges two signature metadata records, keeping the higher-priority one and OR-ing `viaProj`. -/
def SigEdgeMeta.merge (a b : SigEdgeMeta) : SigEdgeMeta :=
  let winner := if a.priority >= b.priority then a else b
  { winner with viaProj := a.viaProj || b.viaProj }

/-- Unified dependency graph combining declaration metadata and all six edge layers. -/
structure UnifiedGraph where
  /-- Set of declaration names in the graph. -/
  nodes : NameSet
  /-- Semantic classification per declaration. -/
  nodeTypes : NameMap DeclarationType
  /-- Defining Lean module per declaration. -/
  nodeModules : NameMap Name
  /-- Docstring per declaration (omitted when absent or empty). -/
  nodeDocstrings : NameMap String
  /-- Declarations registered as typeclass instances (`isInstanceCore`). -/
  nodeInstances : NameSet
  /-- Declarations identified structurally as tactic, macro, or parser infrastructure. -/
  nodeTacticObjects : NameSet := {}
  /-- Structure/class inheritance edges (`extends`). -/
  extendsEdges : NameMap (Array Name)
  /-- Structure field/parameter composition edges. -/
  fieldEdges : NameMap (Array Name)
  /-- Type-signature dependency edges with per-edge metadata. -/
  signatureEdges : NameMap (Array (Name × SigEdgeMeta))
  /-- Proof-body dependency edges (for theorems). -/
  proofEdges : NameMap (Array Name)
  /-- Value-body dependency edges (for definitions and other non-theorem constants). -/
  defEdges : NameMap (Array Name)
  /-- Docstring backtick-reference edges. -/
  docRefEdges : NameMap (Array Name)
  deriving Inhabited

/-- Computes total incoming edge count (across all six edge layers) for every referenced target. -/
def UnifiedGraph.inDegrees (g : UnifiedGraph) : Std.HashMap Name Nat := Id.run do
  let mut deg : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity g.nodes.size
  let addTargets (deg : Std.HashMap Name Nat) (targets : Array Name) : Std.HashMap Name Nat :=
    targets.foldl (init := deg) fun acc t =>
      acc.alter t fun c? => some (c?.getD 0 + 1)
  let addLayer (deg : Std.HashMap Name Nat) (m : NameMap (Array Name)) : Std.HashMap Name Nat :=
    m.foldl (init := deg) fun acc _ targets => addTargets acc targets
  deg := addLayer deg g.extendsEdges
  deg := addLayer deg g.fieldEdges
  deg := g.signatureEdges.foldl (init := deg) fun acc _ targets =>
    targets.foldl (init := acc) fun a (t, _) => a.alter t fun c? => some (c?.getD 0 + 1)
  deg := addLayer deg g.proofEdges
  deg := addLayer deg g.defEdges
  deg := addLayer deg g.docRefEdges
  return deg

end LeanGraph.Types
