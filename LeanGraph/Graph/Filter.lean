/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Paul Lezeau
-/
module

public import Lean.Data.NameMap.Basic
import Lean.Data.NameMap.AdditionalOperations
import LeanGraph.Graph.TransitiveClosure

/-!
# Filtering a Graph

A "graph" in this context is a `NameMap (Array Name)`.
This module provides functions to restrict or contract nodes in a graph.
-/

namespace Lean.NameMap

/-- Restrict an import graph to only the downstream dependencies of `targets`. -/
public def downstreamOf (m : NameMap (Array Name)) (targets : NameSet) : NameMap (Array Name) :=
  let tc := transitiveClosure m
  let P (n : Name) :=
    targets.contains n || ((tc.find? n).getD {}).any fun j => targets.contains j
  m.foldl (init := {}) fun r n i =>
    if P n then r.insert n (i.filter P) else r

/-- Restrict an import graph to only the transitive imports of `targets`. -/
public def upstreamOf (m : NameMap (Array Name)) (targets : NameSet) : NameMap (Array Name) :=
  let tc := transitiveClosure m
  let P (n : Name) :=
    targets.contains n || targets.any fun t => ((tc.find? t).getD {}).contains n
  m.foldl (init := {}) fun r n i =>
    if P n then r.insert n (i.filter P) else r

/--
Collect all unfiltered upstream nodes reachable from `start` by traversing exclusively
through filtered nodes (`filter u == true`) in `graph`.

Uses an iterative DFS with a visited set so cycles among filtered nodes terminate cleanly
and missing keys in `graph` are treated as having no outgoing edges (never panicking).
-/
private def transitiveFilteredUpstream (start : Name) (graph : NameMap (Array Name))
    (filter : Name → Bool) (replacement : Option Name := none) : Array Name := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  let mut outSeen : Std.HashSet Name := {}
  if let some repl := replacement then
    out := out.push repl
    outSeen := outSeen.insert repl
  let mut stack : Array Name := #[start]
  while !stack.isEmpty do
    let some u := stack.back? | break
    stack := stack.pop
    let (seen, visited') := visited.containsThenInsert u
    visited := visited'
    if seen then continue
    for source in (graph.find? u).getD #[] do
      if filter source then
        if !visited.contains source then
          stack := stack.push source
      else
        let (has, outSeen') := outSeen.containsThenInsert source
        outSeen := outSeen'
        if !has then
          out := out.push source
  return out

/--
Filters `graph`, removing all nodes where `filter n` returns `true` and replacing
paths through removed nodes with direct transitive edges between retained nodes.

There is a path between two retained nodes in the filtered graph iff there exists
such a path in the original graph.

If `replacement` is provided, a node with that name is inserted whose outgoing edges
are all retained nodes imported by any removed node, and every retained node that
previously depended on a removed node gains an edge to `replacement`.
-/
public def filterGraph (graph : NameMap (Array Name)) (filter : Name → Bool)
    (replacement : Option Name := none) : NameMap (Array Name) := Id.run do
  let mut replImports : Array Name := #[]
  let mut replSeen : Std.HashSet Name := {}
  if replacement.isSome then
    for (n, deps) in graph do
      if filter n then
        for d in deps do
          if !filter d then
            let (has, replSeen') := replSeen.containsThenInsert d
            replSeen := replSeen'
            if !has then
              replImports := replImports.push d

  let filtered := graph.filterMap fun node edges =>
    if filter node then none
    else Id.run do
      let mut out : Array Name := #[]
      let mut seen : Std.HashSet Name := {}
      for source in edges do
        if filter source then
          for upstream in transitiveFilteredUpstream source graph filter replacement do
            let (has, seen') := seen.containsThenInsert upstream
            seen := seen'
            if !has then
              out := out.push upstream
        else
          let (has, seen') := seen.containsThenInsert source
          seen := seen'
          if !has then
            out := out.push source
      return some out

  match replacement with
  | none      => filtered
  | some repl => filtered.insert repl replImports

end Lean.NameMap
