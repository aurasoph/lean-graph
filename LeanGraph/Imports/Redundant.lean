/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Paul Lezeau
-/
module

public import Lean.Environment
public import Lean.Data.NameMap.Basic
public import Lean.CoreM
import LeanGraph.Imports.LeanGraph

open Lean

/-!
# Redundant Import Detection

Identifies imports that are transitively implied by other imports.

Useful for import hygiene and minimizing unnecessary dependencies.
-/

namespace Lean.Environment

/--
Returns the subset of `imports` that are transitively implied by another module in `imports`.
-/
public def findRedundantImports (env : Environment) (imports : Array Name) : NameSet := Id.run do
  let graph := env.importGraph
  let targetSet : Std.HashSet Name :=
    imports.foldl (init := Std.HashSet.emptyWithCapacity imports.size) (·.insert ·)
  let mut visited : Std.HashSet Name := {}
  let mut redundant : NameSet := {}
  let mut stack : Array Name := imports
  while !stack.isEmpty do
    let some mod := stack.back? | break
    stack := stack.pop
    let (seen, visited') := visited.containsThenInsert mod
    visited := visited'
    if seen then continue
    for dep in (graph.find? mod).getD #[] do
      if targetSet.contains dep then
        redundant := redundant.insert dep
      if !visited.contains dep then
        stack := stack.push dep
  return redundant

end Lean.Environment

/--
Returns the redundant imports (those transitively implied by another import)
of module `n?`, or of the current module when `n?` is `none`.
-/
public def redundantImports (n? : Option Name := none) : CoreM NameSet := do
  let env ← getEnv
  let imports := env.importsOf (n?.getD env.header.mainModule)
  return env.findRedundantImports imports
