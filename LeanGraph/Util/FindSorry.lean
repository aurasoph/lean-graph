/-
Copyright (c) 2026 Jon Eugster. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Eugster
-/
module

public import Lean.Environment
import Lean.Util.Sorry
import LeanGraph.Lean.Environment

namespace LeanGraph

open Lean

/-!
# Sorry Detection

Identifies declarations and modules that contain `sorry` in their type or value.
-/

/-- Returns `true` if `info`'s type or value/proof body contains `sorry`. -/
private def constantHasSorry (info : ConstantInfo) : Bool :=
  info.type.hasSorry ||
  match info with
  | .thmInfo val    => val.value.hasSorry
  | .defnInfo val   => val.value.hasSorry
  | .opaqueInfo val => val.value.hasSorry
  | _               => false

/-- Returns the set of all constant names in `env` whose type or value contains `sorry`. -/
public def allConstantsWithSorry (env : Environment) : NameSet :=
  env.constants.fold (init := ∅) fun acc name info =>
    if constantHasSorry info then acc.insert name else acc

/-- Returns the set of all module names in `env` containing at least one constant with `sorry`. -/
public def allModulesWithSorry (env : Environment) : NameSet :=
  (allConstantsWithSorry env).foldl (init := ∅) fun acc n =>
    match env.moduleOf? n with
    | some mod => acc.insert mod
    | none     => acc

end LeanGraph
