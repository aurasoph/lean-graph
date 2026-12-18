/-
Copyright (c) 2024 LeanGraph Contributors. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanGraph Contributors
-/
module

import Lean.Data.Json
import Lean.DocString
import Lean.Elab.Term
import Lean.Meta.Basic
import Lean.PrettyPrinter
import LeanGraph.Graph.FilterCommon
import LeanGraph.Graph.Unified
import LeanGraph.Lean.Environment
import LeanGraph.Util.CurrentModule

/-!
# `lake exe export_statements`

Exports every explicit Lean declaration in the target module as a JSONL file:
```json
{"name":"Nat.add_comm","module":"Init.Data.Nat.Basic","decl_type":"theorem",
 "signature":"Nat.add_comm : ∀ (n m : ℕ), n + m = m + n","docstring":""}
```

## Running via interpreter (for proper notation)

To get `+`, `*`, `^` instead of `instHAdd.hAdd` etc., run via:
```bash
lake env lean --run MainExportStatements.lean -- --to Mathlib --pretty
```
-/

open Lean Meta PrettyPrinter
open LeanGraph.Types

/-- Maps `DeclarationType` to the long kind name used by `export_statements` JSONL. -/
private def declTypeLongLabel : DeclarationType → String
  | .class       => "class"
  | .structure   => "structure"
  | .instance    => "instance"
  | .theorem     => "theorem"
  | .definition  => "definition"
  | .opaque      => "opaque"
  | .quotient    => "opaque"
  | .axiom       => "axiom"
  | .inductive   => "inductive"
  | .constructor => "constructor"
  | .recursor    => "recursor"
  | .other       => "other"

/--
Tries to pretty-print the signature of `name`.

In normal mode, delegates to `ppSignature`. In pretty mode (`prettyMode := true`),
runs inside `TermElabM` so notation unexpanders (such as `HAdd.hAdd → +`) are active.
-/
private def tryGetSignature (name : Name) (ctx : Core.Context) (s : Core.State)
    (prettyMode : Bool := false) : IO (Option String) := do
  try
    if prettyMode then
      let (fmtWithInfos, _) ← (MetaM.run' do
        Lean.Elab.Term.TermElabM.run' do
          withOptions (fun o => o.setBool `pp.fieldNotation false) do
            ppSignature name
      ).toIO ctx s
      return some (fmtWithInfos.fmt.pretty 120)
    else
      let (fmtWithInfos, _) ← (MetaM.run' (ppSignature name)).toIO ctx s
      return some (fmtWithInfos.fmt.pretty 120)
  catch _ => return none

private structure ExportConfig where
  toModules    : Array Name := #[]
  outFile      : String := "statements.jsonl"
  includeInfra : Bool := false
  includeAll   : Bool := false
  prettyMode   : Bool := false

/-- Parses CLI flags: `--to`, `--output`, `--include-infra`, `--include-aux`, `--pretty`. -/
private def parseArgs (args : List String) : Except String ExportConfig := do
  let arr := args.toArray
  let mut cfg : ExportConfig := {}
  let mut i := 0
  while h : i < arr.size do
    let arg := arr[i]
    if arg == "--to" then
      if hNext : i + 1 < arr.size then
        let modStr := arr[i + 1]
        let names := (modStr.splitOn ",").toArray.filterMap fun s =>
          let t := s.trimAscii
          if t.isEmpty then none else some t.toName
        cfg := { cfg with toModules := cfg.toModules ++ names }
        i := i + 2
      else
        throw "missing value after --to"
    else if arg == "--output" then
      if hNext : i + 1 < arr.size then
        cfg := { cfg with outFile := arr[i + 1] }
        i := i + 2
      else
        throw "missing value after --output"
    else if arg == "--include-infra" then
      cfg := { cfg with includeInfra := true }
      i := i + 1
    else if arg == "--include-aux" then
      cfg := { cfg with includeAll := true }
      i := i + 1
    else if arg == "--pretty" then
      cfg := { cfg with prettyMode := true }
      i := i + 1
    else
      throw s!"unknown option: '{arg}'"
  return cfg

private def exportStatements (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c    => pure c
    | .error e =>
      IO.eprintln s!"export_statements: {e}"
      return 1

  let to ← if cfg.toModules.isEmpty then
    pure #[← LeanGraph.getCurrentModule]
  else
    pure cfg.toModules

  initSearchPath (← findSysroot)

  unsafe Lean.enableInitializersExecution
  let env ← importModules (to.map ({ module := · })) {} (trustLevel := 1024)
    (loadExts := true) (level := .private)
  let ctx   : Core.Context := { options := {}, fileName := "<input>", fileMap := default }
  let state : Core.State   := { env }

  let allowedRoots : Array Name :=
    (to.map Name.getRoot) ++ #[`Init, `Std, `Lean, `Batteries]

  let (count, skipped) ← IO.FS.withFile ⟨cfg.outFile⟩ .write fun handle => do
    let res ← env.constants.foldM (init := (0, 0)) fun (count, skipped) name _ => do
      let userName := privateToUserName name
      if name.isAnonymous || userName.isInternal || name.hasMacroScopes then
        return (count, skipped + 1)
      if !Lean.Environment.shouldIncludeConstant env name cfg.includeAll then
        return (count, skipped + 1)
      let modName : Name := (env.moduleOf? name).getD .anonymous
      let isAllowed := cfg.includeInfra || allowedRoots.any (·.isPrefixOf modName)
      if !isAllowed then
        return (count, skipped + 1)
      match ← tryGetSignature name ctx state cfg.prettyMode with
      | none =>
        return (count, skipped + 1)
      | some sig =>
        let dtype := declTypeLongLabel (LeanGraph.Unified.classifyDeclarationType env name)
        let docstring := (← Lean.findDocString? env name).getD ""
        let row := Json.mkObj [
          ("name",      Json.str name.toString),
          ("module",    Json.str modName.toString),
          ("decl_type", Json.str dtype),
          ("signature", Json.str sig),
          ("docstring", Json.str docstring)
        ]
        handle.putStrLn (Json.compress row)
        let count := count + 1
        if count % 10000 == 0 then
          IO.eprintln s!"[ExportStatements] {count} exported..."
        return (count, skipped)
    handle.flush
    return res

  IO.eprintln s!"[ExportStatements] Done: {count} exported, {skipped} skipped → {cfg.outFile}"
  return 0

/-- Entry point for `lake exe export_statements`. -/
public def main (args : List String) : IO UInt32 :=
  exportStatements args
