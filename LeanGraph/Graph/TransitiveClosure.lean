/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Paul Lezeau
-/
module

public import Lean.Data.NameMap.Basic

/-!
# Transitive Closure and Reduction of a Graph

A "graph" in this context is a `NameMap (Array Name)`.
-/

namespace Lean.NameMap

/--
Computes the transitive closure of an acyclic graph `m`.
Uses an explicit stack to avoid stack overflow on deep graphs such as Mathlib.
-/
public def transitiveClosure (m : NameMap (Array Name)) : NameMap NameSet := Id.run do
  let mut result : NameMap NameSet := {}

  for (startNode, startDeps) in m do
    if result.contains startNode then continue

    let mut stack : List (Name × List Name) := [(startNode, startDeps.toList)]
    let mut visitedInCurrentDfs : Std.HashSet Name := ({} : Std.HashSet Name).insert startNode

    while !stack.isEmpty do
      match stack with
      | [] => break
      | (u, []) :: tail =>
        stack := tail
        let deps := (m.find? u).getD #[]
        let mut uClosure : NameSet := NameSet.ofArray deps
        for d in deps do
          if let some dClosure := result.find? d then
            uClosure := uClosure.union dClosure
        result := result.insert u uClosure
      | (u, v :: vs) :: tail =>
        stack := (u, vs) :: tail
        if result.contains v then
          continue
        let (seen, visited') := visitedInCurrentDfs.containsThenInsert v
        visitedInCurrentDfs := visited'
        if seen then
          continue
        stack := (v, ((m.find? v).getD #[]).toList) :: stack

  return result

/--
Computes the transitive reduction of an acyclic graph `m`, removing an edge
`a → c` whenever `c` is reachable from some other direct dependency `b` of `a`.
-/
public def transitiveReduction (m : NameMap (Array Name)) : NameMap (Array Name) :=
  let closure := transitiveClosure m
  m.foldl (init := {}) fun res n deps =>
    let reducedDeps := deps.filter fun d =>
      !deps.any fun d' => d != d' && ((closure.find? d').getD {}).contains d
    res.insert n reducedDeps

end Lean.NameMap
