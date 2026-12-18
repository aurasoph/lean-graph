/-
Copyright (c) 2025 Kim Morrison. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean.Elab.ParseImportsFast

/-!
# Source-File-Based Import Analysis

Analyzes imports by parsing source files directly, as an alternative to the
`Environment`-based functions in `LeanGraph.Imports`.

- `findImportsFromSource`: parses direct imports from a single file.
- `findTransitiveImportsFromSource`: computes the transitive closure of imports
  starting from a source file.
-/

open Lean System

/--
Parses all imports in the source file at `path` and returns their module names
(excluding `Init`).

Note: this only sees syntactic imports in the source file, not which declarations
are actually used.
-/
public def findImportsFromSource (path : System.FilePath) : IO (Array Name) := do
  return ((← Lean.parseImports' (← IO.FS.readFile path) path.toString).imports.map (·.module)).erase
    `Init

/--
Computes the transitive closure of imports starting from `startPath` by recursively
parsing source files on disk.

When `rootFilter` is `some root`, only modules whose root component equals `root`
are traversed and returned.
-/
public def findTransitiveImportsFromSource
    (startPath : System.FilePath)
    (rootFilter : Option Name := none) : IO NameSet := do
  let matchesFilter (imp : Name) : Bool :=
    match rootFilter with
    | some root => imp.getRoot == root
    | none      => true

  let mut visited : Std.HashSet Name := {}
  let mut result : NameSet := {}
  let mut queue : Array Name := #[]

  for imp in ← findImportsFromSource startPath do
    if matchesFilter imp then
      queue := queue.push imp

  let mut head : Nat := 0
  while h : head < queue.size do
    let mod := queue[head]
    head := head + 1

    let (seen, visited') := visited.containsThenInsert mod
    visited := visited'
    if seen then continue
    result := result.insert mod

    let path := (System.mkFilePath (mod.components.map (·.toString))).addExtension "lean"
    if ← path.pathExists then
      for imp in ← findImportsFromSource path do
        if matchesFilter imp && !visited.contains imp then
          queue := queue.push imp

  return result
