/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Jon Eugster, Evan Wang
-/
module

public import Lean.Data.NameMap.Basic

open Lean

/-!
# DOT Format Export

Utilities for exporting graphs in Graphviz DOT format.

Provides streaming write functionality to handle large graphs (1M+ edges) efficiently
without building the entire output in memory.
-/

/-- Escapes backslashes and double quotes for a Graphviz DOT quoted string. -/
private def dotEscape (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\"" "\\\""

/--
Writes an import graph directly to `handle` in Graphviz `.dot` format.
Streams output in ~10 MB chunks to avoid holding the entire serialized graph in memory.
-/
public def writeDotGraph
    (handle : IO.FS.Handle)
    (graph : NameMap (Array Name))
    (_unused : NameSet := ∅)
    (header := "import_graph")
    (_markedPackage : Option Name := none)
    (_withSorry : NameSet := ∅)
    (_directDeps : NameSet := ∅)
    (_from_ _to : NameSet := ∅) : IO Unit := do
  handle.putStrLn (s!"digraph \"{dotEscape header}\" " ++ "{")

  let mut buffer : String := ""
  for (n, deps) in graph do
    let nEsc := dotEscape n.toString
    buffer := buffer ++ s!"  \"{nEsc}\";\n"
    for dep in deps do
      buffer := buffer ++ s!"  \"{dotEscape dep.toString}\" -> \"{nEsc}\";\n"

    -- Flush in ~10 MB chunks using O(1) `utf8ByteSize` (never O(n) `String.length`).
    if buffer.utf8ByteSize > 10_000_000 then
      handle.putStr buffer
      handle.flush
      buffer := ""

  if !buffer.isEmpty then
    handle.putStr buffer
    handle.flush

  handle.putStrLn "}"
  handle.flush

/--
Serializes `graph` to a Graphviz `.dot` string.

For very large graphs (1M+ edges), prefer `writeDotGraph` to stream directly to a file handle.
-/
public def asDotGraph
    (graph : NameMap (Array Name))
    (_unused : NameSet := ∅)
    (header := "import_graph")
    (_markedPackage : Option Name := none)
    (_withSorry : NameSet := ∅)
    (_directDeps : NameSet := ∅)
    (_from_ _to : NameSet := ∅) : String := Id.run do
  let mut lines : Array String := #[s!"digraph \"{dotEscape header}\" " ++ "{"]
  for (n, deps) in graph do
    let nEsc := dotEscape n.toString
    lines := lines.push s!"  \"{nEsc}\";"
    for dep in deps do
      lines := lines.push s!"  \"{dotEscape dep.toString}\" -> \"{nEsc}\";"
  lines := lines.push "}"
  return "\n".intercalate lines.toList
