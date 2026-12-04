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

end LeanGraphTest.ProofDeps
