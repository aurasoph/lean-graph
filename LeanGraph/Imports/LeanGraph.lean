/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Paul Lezeau
-/
module

public import Lean.Environment
public import Lean.Data.NameMap.Basic

/-!
# Import Graph Analysis

Core utilities for analyzing module import relationships.

Provides functions to extract import structure from the Lean environment,
forming the basis for module-level dependency analysis.
-/

namespace Lean.Environment

/-- Returns the direct imports of module `n` in `env` (excluding `Init` for imported modules). -/
public def importsOf (env : Environment) (n : Name) : Array Name :=
  if n == env.header.mainModule then
    env.header.imports.map Import.module
  else match env.getModuleIdx? n with
    | some idx =>
      match env.header.moduleData[idx.toNat]? with
      | some data => (data.imports.map Import.module).filter (· != `Init)
      | none      => #[]
    | none => #[]

/-- Constructs the transitive import graph reachable from `env.header.mainModule`. -/
public def importGraph (env : Environment) : NameMap (Array Name) := Id.run do
  let main := env.header.mainModule
  let mainImports := env.header.imports.map Import.module
  let mut graph : NameMap (Array Name) :=
    if main.isAnonymous then {} else ({} : NameMap _).insert main mainImports
  let mut stack : Array Name := mainImports
  while !stack.isEmpty do
    let some mod := stack.back? | break
    stack := stack.pop
    if mod.isAnonymous || graph.contains mod then continue
    let imps := env.importsOf mod
    graph := graph.insert mod imps
    for imp in imps do
      if !imp.isAnonymous && !graph.contains imp then
        stack := stack.push imp
  return graph

end Lean.Environment
