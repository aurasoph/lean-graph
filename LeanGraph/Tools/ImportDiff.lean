/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Paul Lezeau
-/
module

public meta import Lean.Elab.Command

/-!
# Import Diff

IDE command to compute new transitive imports added when modules are imported.
-/

public meta section

open Lean

/--
`#import_diff foo bar ...` computes the new transitive imports added to the current file
when `foo, bar, ...` are added to its imports versus when they are removed.

Works even when some of the named modules are already imported.
-/
elab "#import_diff" n:ident* : command => do
  let names : Array Name := n.map (·.getId)
  let nameSet : Std.HashSet Name := names.foldl (init := {}) (·.insert ·)
  let sp ← searchPathRef.get
  for name in names do
    if (← sp.findWithExt "olean" name).isSome then continue
    throwError m!"File {name} cannot be found."
  let env ← getEnv
  let currentAllImports : Std.HashSet Name :=
    env.allImportedModuleNames.foldl (init := {}) (·.insert ·)
  let redundancies := names.filter currentAllImports.contains
  unless redundancies.isEmpty do
    let out := "\n".intercalate <| (redundancies.map Name.toString).qsort (· < ·) |>.toList
    Lean.logInfo m!"The following are already imported (possibly transitively):\n{out}"
  let currentImports := env.imports
  let reducedImports := currentImports.filter (!nameSet.contains ·.module)
  let extendedImports := currentImports ++ names.map ({ module := · })
  let reducedAll : Std.HashSet Name :=
    (← Lean.importModules reducedImports {}).allImportedModuleNames.foldl (init := {}) (·.insert ·)
  let extendedAll := (← Lean.importModules extendedImports {}).allImportedModuleNames
  let importDiff := extendedAll.filter (!reducedAll.contains ·)
  let out := "\n".intercalate <| (importDiff.map Name.toString).qsort (· < ·) |>.toList
  Lean.logInfo s!"Found {importDiff.size} additional imports:\n{out}"
