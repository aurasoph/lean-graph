/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean.CoreM
public import Lean.Data.NameMap.Basic
public import Lean.Environment
import LeanGraph.Lean.Environment

/-!
# Required Modules Analysis

Identifies which modules are required for each declaration's dependencies,
computing the minimal set of module imports needed to support a declaration or module.
-/

public section

namespace Lean

open Lean

/--
Returns the names of the modules in which constants used in `n` were defined
(excluding `Init.*`).

Note that this does not account for tactics and syntax used in `n`, so the
results may not suffice as imports.
-/
def Name.requiredModules (n : Name) : CoreM NameSet := do
  let env ← getEnv
  let mut requiredModules : NameSet := {}
  let ci ← getConstInfo n
  for dep in ci.getUsedConstantsAsSet do
    if let some m := env.moduleOf? dep then
      if !(`Init).isPrefixOf m then
        requiredModules := requiredModules.insert m
  return requiredModules

/--
Returns the names of the constants used in `s`, and the constants they use transitively.
-/
def NameSet.transitivelyUsedConstants (s : NameSet) : CoreM NameSet := do
  let mut usedConstants : NameSet := {}
  let mut toProcess : NameSet := s
  while !toProcess.isEmpty do
    let some current := toProcess.min? | break
    toProcess := toProcess.erase current
    usedConstants := usedConstants.insert current
    for m in (← getConstInfo current).getUsedConstantsAsSet do
      if !usedConstants.contains m then
        toProcess := toProcess.insert m
  return usedConstants

/--
Returns the names of the constants used in `n`, and the constants they use transitively.
-/
def Name.transitivelyUsedConstants (n : Name) : CoreM NameSet :=
  NameSet.transitivelyUsedConstants {n}

/--
Returns the names of the modules in which constants used transitively in `s` were defined.

Note that this does not account for tactics and syntax, so the results may not suffice as imports.
-/
def NameSet.transitivelyRequiredModules (s : NameSet) (env : Environment) : CoreM NameSet := do
  let mut requiredModules : NameSet := {}
  for m in ← s.transitivelyUsedConstants do
    if let some mod := env.moduleOf? m then
      requiredModules := requiredModules.insert mod
  return requiredModules

/--
Returns the names of the modules in which constants used transitively in `n` were defined.

Note that this does not account for tactics and syntax, so the results may not suffice as imports.
-/
def Name.transitivelyRequiredModules (n : Name) (env : Environment) : CoreM NameSet :=
  NameSet.transitivelyRequiredModules {n} env

/--
Finds all non-internal constants defined in `module`, and returns all modules
containing constants transitively required by them.
-/
def Environment.transitivelyRequiredModules (env : Environment) (module : Name) : CoreM NameSet := do
  let constants : NameSet :=
    match env.getModuleIdx? module with
    | some idx =>
      match env.header.moduleData[idx.toNat]? with
      | some data =>
        data.constNames.foldl (init := {}) fun acc c =>
          if c.isInternal then acc else acc.insert c
      | none => {}
    | none =>
      if module == env.header.mainModule then
        env.constants.map₂.foldl (init := {}) fun acc c _ =>
          if c.isInternal then acc else acc.insert c
      else
        {}
  constants.transitivelyRequiredModules env

/--
Computes all modules transitively required by each module in `modules`.
Equivalent to calling `transitivelyRequiredModules` on each module, sharing work across modules.
-/
def Environment.transitivelyRequiredModules' (env : Environment) (modules : List Name)
    (verbose : Bool := false) : CoreM (NameMap NameSet) := do
  let modNames := env.header.moduleNames
  let N := modNames.size
  let modToIdx : Std.HashMap Name Nat := Id.run do
    let mut map : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity N
    for h : i in 0...N do
      map := map.insert modNames[i] i
    return map
  let toBitVec (s : NameSet) : BitVec N :=
    s.foldl (init := 0) fun b n =>
      match modToIdx[n]? with
      | some idx => b ||| BitVec.twoPow N idx
      | none     => b
  let toNameSet (b : BitVec N) : NameSet := Id.run do
    let mut s : NameSet := {}
    for h : i in 0...N do
      if b.getLsbD i then
        s := s.insert modNames[i]
    return s

  let mut c2m : Std.HashMap Name (BitVec N) := {}
  let mut pushed : Std.HashSet Name := {}
  let mut result : NameMap NameSet := {}
  for m in modules do
    if verbose then
      IO.println s!"Processing module {m}"
    let some mIdx := modToIdx[m]? | do
      result := result.insert m {}
      continue
    let some mData := env.header.moduleData[mIdx]? | do
      result := result.insert m {}
      continue
    let mut r : BitVec N := 0
    for n in mData.constNames do
      if !n.isInternal then
        -- Explicit stack avoids recursion-depth overflow on Mathlib.
        -- Each constant is visited twice: once to push its direct dependencies,
        -- then again to union their module bitvectors.
        let mut stack : List (Name × Option NameSet) := [(n, none)]
        pushed := pushed.insert n
        while !stack.isEmpty do
          match stack with
          | [] => break
          | (c, used?) :: tail =>
            stack := tail
            match used? with
            | none =>
              if !c2m.contains c then
                let used := (← getConstInfo c).getUsedConstantsAsSet
                stack := (c, some used) :: stack
                for u in used do
                  let (seen, pushed') := pushed.containsThenInsert u
                  pushed := pushed'
                  if !seen then
                    stack := (u, none) :: stack
            | some used =>
              let usedModules : NameSet :=
                used.foldl (init := {}) fun s u =>
                  match env.moduleOf? u with
                  | some mod => s.insert mod
                  | none     => s
              let transitivelyUsed : BitVec N :=
                used.foldl (init := toBitVec usedModules) fun s u => s ||| c2m.getD u 0
              c2m := c2m.insert c transitivelyUsed
        r := r ||| c2m.getD n 0
    result := result.insert m (toNameSet r)
  return result

/--
Returns the names of the modules in which constants used in the current file were defined
(excluding `Init.*`).

Note that this does not account for tactics and syntax used in the file, so the
results may not suffice as imports.
-/
def Environment.requiredModules (env : Environment) : NameSet := Id.run do
  let mut requiredModules : NameSet := {}
  for (_, ci) in env.constants.map₂ do
    for n in ci.getUsedConstantsAsSet do
      if let some m := env.moduleOf? n then
        if !(`Init).isPrefixOf m then
          requiredModules := requiredModules.insert m
  return requiredModules

end Lean
