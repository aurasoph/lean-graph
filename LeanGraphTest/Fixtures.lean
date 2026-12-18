/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/
module

public import Lean.Meta.Basic
public import Lean.Parser.Extension

/-!
# Test Fixtures (`module` file with public, private, and tactic declarations)

Provides compiled `.olean` + `.olean.private` declarations covering:
- public and private definitions and theorems
- structures (with field projections), classes, and typeclass instances
- inductives and mutual inductives (with constructors and recursors)
- nested `where` helpers (command siblings)
- structural tactic/syntax objects (`MetaM`, `ParserDescr`, `syntax`)
-/

namespace LeanGraphTest.Fixtures

/-- A 2D point structure for testing structure classification and projections. -/
public structure Point where
  x : Nat
  y : Nat
  deriving BEq, Repr

/-- A structure extending `Point` with a label, testing `extends` edges. -/
public structure LabeledPoint extends Point where
  label : String

/-- A structure with a custom constructor referencing `Point`, testing `field` and `docref` edges. -/
public structure CustomBox where
  mkCustom ::
  origin : Point
  count : Nat

/-- Typeclass for testing class and instance classification. -/
public class HasWeight (α : Type) where
  weight : α → Nat

public instance instHasWeightPoint : HasWeight Point where
  weight p := p.x + p.y

/-- Simple inductive type with two constructors. -/
public inductive Tree where
  | leaf : Nat → Tree
  | node : Tree → Tree → Tree

mutual
  public inductive EvenNat where
    | zero : EvenNat
    | succ : OddNat → EvenNat

  public inductive OddNat where
    | succ : EvenNat → OddNat
end

/-- Public helper docstring. -/
public def pubHelper (n : Nat) : Nat :=
  n + 1

private def privHelper (n : Nat) : Nat :=
  pubHelper n + 2

public def withWhere (n : Nat) : Nat :=
  go n
where
  go (k : Nat) : Nat := k + pubHelper n

public theorem pubThm (n : Nat) : pubHelper n + 2 = n + 3 := by
  change privHelper n = n + 3
  rfl

private theorem privThm (n : Nat) : privHelper n = pubHelper n + 2 :=
  rfl

public def sampleMetaFn : Lean.Meta.MetaM Unit :=
  pure ()

public def sampleParserDescr : Lean.ParserDescr :=
  Lean.ParserDescr.symbol "leangraph_sample_token"

syntax (name := sampleSyntax) "leangraph_sample_syntax" : term

macro (name := sampleMacro) "leangraph_sample_macro" : term => `(Nat.zero)

end LeanGraphTest.Fixtures
