import LeanGraph.Graph.ProofDeps
import Lean.Elab.Command

namespace LeanGraphTest.ProofDeps

open Lean

def d : Nat := 0
theorem t : d = d := rfl
theorem d_def : d = (fun (_ : d = d) => 0) t := rfl

def hiddenDependency (n : Nat) : Nat := n + 1

-- Reproduce the declarations emitted by Mathlib's irreducible_def command
-- without adding a Mathlib dependency.
def definition (n : Nat) : Nat := hiddenDependency n
opaque wrapped : Subtype (Eq @definition) := ⟨_, rfl⟩

local elab "wrappedValue" : term =>
  return mkProj ``Subtype 0 (mkConst ``wrapped)

def wrappedDef : Nat → Nat := wrappedValue

theorem wrappedDef_def (n : Nat) : wrappedDef n = hiddenDependency n := by
  delta wrappedDef
  rw [show wrapped = ⟨@definition, rfl⟩ from Subtype.ext wrapped.2.symm]
  rfl

-- Even a real wrapper can have a hand-written sibling with a forward reference.
def otherWrappedDef : Nat → Nat := wrappedValue
theorem otherSupport : otherWrappedDef = otherWrappedDef := rfl
theorem otherWrappedDef_def (n : Nat) :
    otherWrappedDef n = (fun (_ : otherWrappedDef = otherWrappedDef) =>
      hiddenDependency n) otherSupport := by
  change otherWrappedDef n = hiddenDependency n
  delta otherWrappedDef
  rw [show wrapped = ⟨@definition, rfl⟩ from Subtype.ext wrapped.2.symm]
  rfl

attribute [irreducible] wrappedDef definition

run_cmd do
  let env ← getEnv
  let deps (name : Name) : Elab.Command.CommandElabM (Array Name) := do
    let some info := env.find? name | throwError "Missing fixture {name}"
    return env.valueDeps name info

  let ordinary ← deps ``d
  let some (.defnInfo ordinaryInfo) := env.find? ``d | throwError "Missing fixture d"
  unless ordinary == ordinaryInfo.value.getUsedConstants do
    throwError "Unexpected dependencies for d: {ordinary}"
  unless (← deps ``t).contains ``d do
    throwError "Expected t to depend on d"

  let recovered ← deps ``wrappedDef
  unless recovered.contains ``wrapped && recovered.contains ``hiddenDependency do
    throwError "Expected both the wrapper and the hidden dependency: {recovered}"
  if recovered.contains ``wrappedDef || recovered.contains ``wrappedDef_def then
    throwError "Unexpected cycle through wrappedDef or its sibling: {recovered}"

  let other ← deps ``otherWrappedDef
  if other.contains ``otherWrappedDef || other.contains ``otherSupport then
    throwError "Unexpected cycle through the hand-written sibling: {other}"

private def check (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"[ProofDepsTests] FAILED: {msg}")

/-- Runtime test suite for `valueDeps` (fast path + `irreducible_def`) and `valueDepsComplete`. -/
def runProofDepsTests (env : Environment) : IO Unit := do
  let getDeps (n : Name) : IO (Array Name) := do
    let some info := env.find? n | throw (IO.userError s!"Missing fixture {n}")
    return env.valueDeps n info

  -- 1. Fast path (irredDeps.isEmpty) on ordinary definition
  let some (.defnInfo dInfo) := env.find? ``d | throw (IO.userError "Missing d")
  let dDeps ← getDeps ``d
  check (dDeps == dInfo.value.getUsedConstants) s!"Fast path mismatch for d: {dDeps}"

  -- 2. Theorem proof body dependency
  let tDeps ← getDeps ``t
  check (tDeps.contains ``d) s!"Expected t to depend on d, got {tDeps}"

  -- 3. irreducible_def hidden dependency recovery without cycles
  let recovered ← getDeps ``wrappedDef
  check (recovered.contains ``wrapped && recovered.contains ``hiddenDependency)
    s!"Expected wrapped and hiddenDependency in {recovered}"
  check (!recovered.contains ``wrappedDef && !recovered.contains ``wrappedDef_def)
    s!"Unexpected cycle in {recovered}"

  let other ← getDeps ``otherWrappedDef
  check (!other.contains ``otherWrappedDef && !other.contains ``otherSupport)
    s!"Unexpected forward cycle in {other}"

  -- 4. valueDepsComplete on .inductInfo (constructors and mutual siblings, no self-loop)
  let some treeInfo := env.find? `LeanGraphTest.Fixtures.Tree
    | throw (IO.userError "Missing Fixtures.Tree")
  check ((env.valueDeps `LeanGraphTest.Fixtures.Tree treeInfo).isEmpty)
    "valueDeps on inductive should remain empty for backwards compatibility"
  let treeComplete := env.valueDepsComplete `LeanGraphTest.Fixtures.Tree treeInfo
  check (treeComplete.contains `LeanGraphTest.Fixtures.Tree.leaf)
    s!"Expected Tree.leaf in valueDepsComplete: {treeComplete}"
  check (treeComplete.contains `LeanGraphTest.Fixtures.Tree.node)
    s!"Expected Tree.node in valueDepsComplete: {treeComplete}"
  check (!treeComplete.contains `LeanGraphTest.Fixtures.Tree)
    s!"valueDepsComplete must not self-loop on Tree: {treeComplete}"

  let some evenInfo := env.find? `LeanGraphTest.Fixtures.EvenNat
    | throw (IO.userError "Missing Fixtures.EvenNat")
  let evenComplete := env.valueDepsComplete `LeanGraphTest.Fixtures.EvenNat evenInfo
  check (evenComplete.contains `LeanGraphTest.Fixtures.EvenNat.zero &&
          evenComplete.contains `LeanGraphTest.Fixtures.EvenNat.succ &&
          evenComplete.contains `LeanGraphTest.Fixtures.OddNat)
    s!"Expected EvenNat ctors and mutual sibling OddNat, got {evenComplete}"
  check (!evenComplete.contains `LeanGraphTest.Fixtures.EvenNat)
    s!"Unexpected self-edge on EvenNat: {evenComplete}"

  -- 5. valueDepsComplete on .recInfo (collects constants in rules.rhs, deduplicated)
  let syntheticRec : ConstantInfo := .recInfo {
    name := `Synthetic.rec
    levelParams := []
    type := mkSort .zero
    all := [`Synthetic]
    numParams := 0
    numIndices := 0
    numMotives := 1
    numMinors := 2
    rules := [
      { ctor := `Synthetic.c1, nfields := 0, rhs := mkApp (mkConst ``Nat.add) (mkConst ``Nat.zero) },
      { ctor := `Synthetic.c2, nfields := 1, rhs := mkApp (mkConst ``Nat.add) (mkConst ``Nat.succ) }
    ]
    k := false
    isUnsafe := false
  }
  let recComplete := env.valueDepsComplete `Synthetic.rec syntheticRec
  check (recComplete.contains ``Nat.add && recComplete.contains ``Nat.zero && recComplete.contains ``Nat.succ)
    s!"Expected recursor rule rhs constants, got {recComplete}"
  check (recComplete.size == 3)
    s!"Expected deduplicated 3 constants from recursor rules, got {recComplete}"

  IO.println "✓ ProofDepsTests passed (fast path, irreducible_def, inductInfo, recInfo)"

end LeanGraphTest.ProofDeps
