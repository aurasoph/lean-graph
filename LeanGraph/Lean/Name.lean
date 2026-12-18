/-
Copyright (c) 2023 Jon Eugster. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Eugster
-/
module

import LeanGraph.Graph.Origin
public import Lean.CoreM

/-!
# Name Utilities

Environment name enumeration and root-module helpers for `LeanGraph`.
-/

namespace Lean.Name

open Lean

namespace LeanGraph

/--
Adapted from `Mathlib.Lean.Name`: excludes `Lean.*` declarations plus the shared,
private-aware `LeanGraph.Origin.isBlackListedDecl` (internal details, kernel
auxiliaries, recursors, matchers).
-/
private def isBlackListed (declName : Name) : CoreM Bool := do
  if declName.getRoot == `Lean then return true
  return _root_.LeanGraph.Origin.isBlackListedDecl (← getEnv) declName

/--
Retrieves all non-blacklisted constant names in the environment satisfying `p`.

Adapted from `Mathlib.Lean.Name`.
-/
public def allNames (p : Name → Bool) : CoreM (Array Name) := do
  (← getEnv).constants.foldM (init := #[]) fun names n _ => do
    if p n && !(← isBlackListed n) then
      return names.push n
    else
      return names

/--
Retrieves all non-blacklisted constant names in the environment satisfying `p`,
grouped by the module in which they are defined.

Adapted from `Mathlib.Lean.Name`.
-/
public def allNamesByModule (p : Name → Bool) : CoreM (Std.HashMap Name (Array Name)) := do
  (← getEnv).constants.foldM (init := ∅) fun names n _ => do
    if p n && !(← isBlackListed n) then
      let some m ← findModuleOf? n | return names
      return names.alter m fun
        | some others => some (others.push n)
        | none        => some #[n]
    else
      return names

/--
Returns the root (first) component of `name` (e.g. `LeanGraph.Lean.Name` → `LeanGraph`).
Returns `.anonymous` for `.anonymous`.
-/
public def getModule (name : Name) : Name :=
  name.getRoot

end LeanGraph

end Lean.Name
