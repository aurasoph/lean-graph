/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/
module

public import Lean.Environment
public import Lean.Data.DeclarationRange
import Lean.AuxRecursor
import Lean.Compiler.MetaAttr
import Lean.DeclarationRange
import Lean.Elab.Command
import Lean.Elab.Tactic.Basic
import Lean.Elab.Term.TermElabM
import Lean.Elab.Util
import Lean.Meta.Eqns
import Lean.Meta.Instances
import Lean.Meta.Match.MatcherInfo
import Lean.ProjFns
import Lean.Structure

open Lean

/-!
# Compact Declaration Origin & Structural Tactic-Object Detection

Extracts compact, allocation-light metadata about Lean declarations directly
from the persisted `Environment` (no `Json`, no `CoreM` required):

- `DeclRange`: 16-byte source span `(startLine, startCol, endLine, endCol : UInt32)`
- `DeclOrigin`: packed `UInt16` bitfield flags plus optional `DeclRange` and
  structure field projection names
- Structural tactic/syntax detection (`buildElabDeclSet`, `isTacticObject`):
  replaces namespace-prefix lists with structural checks against Lean's
  elaborator attributes, elaboration monads, and syntax/parser descriptors.
-/

namespace LeanGraph.Origin

/-- Compact source span of a declaration (1-based line, 0-based column). -/
public structure DeclRange where
  startLine : UInt32
  startCol  : UInt32
  endLine   : UInt32
  endCol    : UInt32
  deriving Inhabited, BEq, Hashable, Repr

/-- Whether `outer` contains `inner` (inclusive on both endpoints). -/
public def DeclRange.contains (outer inner : DeclRange) : Bool :=
  let le (l1 c1 l2 c2 : UInt32) : Bool := l1 < l2 || (l1 == l2 && c1 ≤ c2)
  le outer.startLine outer.startCol inner.startLine inner.startCol &&
  le inner.endLine inner.endCol outer.endLine outer.endCol

/-- Convert a `DeclRange` to the 4-element `#[startLine, startCol, endLine, endCol]` array. -/
public def DeclRange.toArray (r : DeclRange) : Array Nat :=
  #[r.startLine.toNat, r.startCol.toNat, r.endLine.toNat, r.endCol.toNat]

/--
Compact per-declaration origin metadata with bit-packed `UInt16` flags.

Bit layout of `flags`:
- bit 0 (0x0001): `generated`
- bit 1 (0x0002): `userWritten`
- bit 2 (0x0004): `isPrivate`
- bit 3 (0x0008): `isInstance`
- bit 4 (0x0010): `isProjection`
- bit 5 (0x0020): `isMeta`
- bit 6 (0x0040): `isTacticOrSyntax`
- bit 7 (0x0080): `isEqnThm`
- bit 8 (0x0100): `isReserved`
-/
public structure DeclOrigin where
  flags       : UInt16 := 0
  range?      : Option DeclRange := none
  projections : Array Name := #[]
  deriving Inhabited, BEq, Repr

/-- Bit flag: declaration is compiler- or kernel-generated. -/
public def flagGenerated      : UInt16 := 0x0001
/-- Bit flag: declaration has source ranges and is not generated. -/
public def flagUserWritten    : UInt16 := 0x0002
/-- Bit flag: declaration has a `_private.*` kernel name. -/
public def flagPrivate        : UInt16 := 0x0004
/-- Bit flag: declaration is registered as a typeclass instance. -/
public def flagInstance       : UInt16 := 0x0008
/-- Bit flag: declaration is a structure projection function. -/
public def flagProjection     : UInt16 := 0x0010
/-- Bit flag: declaration is marked `meta`. -/
public def flagMeta           : UInt16 := 0x0020
/-- Bit flag: declaration is tactic, macro, or parser/syntax infrastructure. -/
public def flagTacticOrSyntax : UInt16 := 0x0040
/-- Bit flag: declaration is an auto-generated equation theorem. -/
public def flagEqnThm         : UInt16 := 0x0080
/-- Bit flag: declaration is a reserved name. -/
public def flagReserved       : UInt16 := 0x0100

/-- Returns `true` if `o` is compiler- or kernel-generated. -/
public def DeclOrigin.generated        (o : DeclOrigin) : Bool := (o.flags &&& flagGenerated) != 0
/-- Returns `true` if `o` has source ranges and is not generated. -/
public def DeclOrigin.userWritten      (o : DeclOrigin) : Bool := (o.flags &&& flagUserWritten) != 0
/-- Returns `true` if `o` is a `private` declaration. -/
public def DeclOrigin.isPrivate        (o : DeclOrigin) : Bool := (o.flags &&& flagPrivate) != 0
/-- Returns `true` if `o` is a typeclass instance. -/
public def DeclOrigin.isInstance       (o : DeclOrigin) : Bool := (o.flags &&& flagInstance) != 0
/-- Returns `true` if `o` is a structure projection function. -/
public def DeclOrigin.isProjection     (o : DeclOrigin) : Bool := (o.flags &&& flagProjection) != 0
/-- Returns `true` if `o` is marked `meta`. -/
public def DeclOrigin.isMeta           (o : DeclOrigin) : Bool := (o.flags &&& flagMeta) != 0
/-- Returns `true` if `o` is tactic, macro, or parser/syntax infrastructure. -/
public def DeclOrigin.isTacticOrSyntax (o : DeclOrigin) : Bool :=
  (o.flags &&& flagTacticOrSyntax) != 0
/-- Returns `true` if `o` is an equation theorem. -/
public def DeclOrigin.isEqnThm         (o : DeclOrigin) : Bool := (o.flags &&& flagEqnThm) != 0
/-- Returns `true` if `o` is a reserved name. -/
public def DeclOrigin.isReserved       (o : DeclOrigin) : Bool := (o.flags &&& flagReserved) != 0
/-- Returns `true` if `o` has persisted source declaration ranges. -/
public def DeclOrigin.hasDeclRanges    (o : DeclOrigin) : Bool := o.range?.isSome

/-! ### Structural tactic-object detection

`is_tactic_object` is set when any of three structural predicates fire:
- the declName is registered in `tacticElabAttribute` / `termElabAttribute` /
  `commandElabAttribute` / `macroAttribute` (it is an elaborator/macro);
- the type's ultimate conclusion returns one of the elaboration monads
  (`TacticM`, `TermElabM`, `CommandElabM`, `MacroM`, `MetaM`, `CoreM`, `IO`,
  `Tactic`, `TermElab`, `CommandElab`, `Macro`);
- the type's head is a parser/syntax descriptor (`ParserDescr`,
  `TrailingParserDescr`, `TSyntax`).
-/

/-- Collect declNames registered in `tactic` / `term_elab` / `command_elab` / `macro` attributes. -/
public def buildElabDeclSet (env : Environment) : Std.HashSet Name := Id.run do
  let mut s : Std.HashSet Name := {}
  let tac  := Lean.Elab.Tactic.tacticElabAttribute.ext.getState env
  let term := Lean.Elab.Term.termElabAttribute.ext.getState env
  let cmd  := Lean.Elab.Command.commandElabAttribute.ext.getState env
  let mac  := Lean.Elab.macroAttribute.ext.getState env
  s := tac.declNames.fold  (init := s) fun acc n => acc.insert n
  s := term.declNames.fold (init := s) fun acc n => acc.insert n
  s := cmd.declNames.fold  (init := s) fun acc n => acc.insert n
  s := mac.declNames.fold  (init := s) fun acc n => acc.insert n
  return s

private def piBody : Expr → Expr
  | .forallE _ _ b _ => piBody b
  | .mdata _ b       => piBody b
  | e => e

private def headConstName? : Expr → Option Name
  | .const n _ => some n
  | .app f _   => headConstName? f
  | .mdata _ e => headConstName? e
  | _ => none

/-- Type's ultimate conclusion returns one of the elaboration monads or handler types. -/
public def returnsElabMonad (info : ConstantInfo) : Bool :=
  match headConstName? (piBody info.type) with
  | some n =>
    n == ``Lean.Elab.Tactic.TacticM ||
    n == ``Lean.Elab.Term.TermElabM ||
    n == ``Lean.Elab.Command.CommandElabM ||
    n == ``Lean.MacroM ||
    n == ``Lean.Meta.MetaM ||
    n == ``Lean.CoreM ||
    n == ``IO ||
    n == ``Lean.Elab.Tactic.Tactic ||
    n == ``Lean.Elab.Term.TermElab ||
    n == ``Lean.Elab.Command.CommandElab ||
    n == ``Lean.Macro
  | none => false

/-- Type's ultimate conclusion head is a parser/syntax descriptor. -/
public def isSyntaxDescr (info : ConstantInfo) : Bool :=
  match headConstName? (piBody info.type) with
  | some n =>
    n == ``Lean.ParserDescr ||
    n == ``Lean.TrailingParserDescr ||
    n == ``Lean.TSyntax
  | none => false

/-- Structural tactic/syntax infrastructure predicate. -/
public def isTacticObject (elabSet : Std.HashSet Name) (name : Name) (info : ConstantInfo) : Bool :=
  elabSet.contains name || returnsElabMonad info || isSyntaxDescr info

/--
Pure lookup of persisted declaration ranges across both `.exported` (private
declarations imported with `level := .private`) and `.server` levels.
-/
public def findDeclRangesCore? (env : Environment) (name : Name) : Option DeclarationRanges :=
  Lean.declRangeExt.find? (level := .exported) env name <|>
    Lean.declRangeExt.find? (level := .server) env name

/-- Compress a persisted `DeclarationRanges` (full `range`) into a 16-byte `DeclRange`. -/
public def DeclRange.ofRanges (r : DeclarationRanges) : DeclRange :=
  { startLine := r.range.pos.line.toUInt32
    startCol  := r.range.pos.column.toUInt32
    endLine   := r.range.endPos.line.toUInt32
    endCol    := r.range.endPos.column.toUInt32 }

/-! ### Shared declaration blacklist

Single source of truth for "compiler/kernel-generated, never human-facing"
declarations. Used by `Lean.Environment.shouldIncludeConstant` (`FilterCommon`),
the GEXF per-file declaration counter, and `Lean.Name.LeanGraph.allNames`.
-/

/--
Kernel/elaborator-generated auxiliaries attached to inductive types: auxiliary
recursors (`casesOn`, `recOn`, `brecOn`, `below`, …), `noConfusion`, and
recursors (`rec`).
-/
public def isKernelAuxDecl (env : Environment) (name : Name) : Bool :=
  isAuxRecursor env name || isNoConfusion env name || isRecCore env name

/--
Shared, private-aware declaration blacklist: internal-detail names (checked
*after* `privateToUserName`, so non-`public` declarations of `module` files are
not dropped), kernel auxiliaries (`isKernelAuxDecl`), and `match_N` matchers.
-/
public def isBlackListedDecl (env : Environment) (name : Name) : Bool :=
  (privateToUserName name).isInternalDetail ||
  isKernelAuxDecl env name ||
  Lean.Meta.isMatcherCore env name

private def collectOriginCore (env : Environment) (elabSet : Std.HashSet Name)
    (eqnInv : PHashMap Name Name) (name : Name) : DeclOrigin := Id.run do
  let userName := privateToUserName name
  let isPriv   := isPrivateName name
  let isInst   := Lean.Meta.isInstanceCore env name
  let isProj   := env.isProjectionFn name
  let isMeta   := Lean.isMarkedMeta env name
  let isEqn    := eqnInv.contains name
  let isRes    := Lean.isReservedName env name
  let isAux    := isKernelAuxDecl env name
  let isTac    := match env.find? name with
    | some info => isTacticObject elabSet name info
    | none      => elabSet.contains name
  let generated :=
    userName.isInternalDetail || userName.isInternal ||
    isAux || Lean.Meta.isMatcherCore env name || isEqn || isRes
  let ranges? :=
    if isAux then
      findDeclRangesCore? env name.getPrefix <|> findDeclRangesCore? env name
    else
      findDeclRangesCore? env name
  let range? := ranges?.map DeclRange.ofRanges
  let userWritten := range?.isSome && !generated
  let projections :=
    (Lean.getStructureInfo? env name).map (fun info => info.fieldInfo.map (·.projFn)) |>.getD #[]
  let mut flags : UInt16 := 0
  if generated   then flags := flags ||| flagGenerated
  if userWritten then flags := flags ||| flagUserWritten
  if isPriv      then flags := flags ||| flagPrivate
  if isInst      then flags := flags ||| flagInstance
  if isProj      then flags := flags ||| flagProjection
  if isMeta      then flags := flags ||| flagMeta
  if isTac       then flags := flags ||| flagTacticOrSyntax
  if isEqn       then flags := flags ||| flagEqnThm
  if isRes       then flags := flags ||| flagReserved
  { flags, range?, projections }

/-- Collect compact `DeclOrigin` for a single declaration using a prebuilt `elabSet`. -/
public def collectOriginWith (env : Environment) (elabSet : Std.HashSet Name)
    (name : Name) : DeclOrigin :=
  let eqnInv := (Lean.Meta.eqnsExt.getState env).mapInv
  collectOriginCore env elabSet eqnInv name

/-- Collect compact `DeclOrigin` for a single declaration. -/
public def collectOrigin (env : Environment) (name : Name) : DeclOrigin :=
  collectOriginWith env (buildElabDeclSet env) name

/--
Collect compact `DeclOrigin` metadata for all `names` in a single pass.
Precomputes the elaborator attribute set and equation-theorem map once,
is private-name aware, and performs zero `Json` allocations.
-/
public def collectOrigins (env : Environment) (names : Array Name) :
    Std.HashMap Name DeclOrigin := Id.run do
  let elabSet := buildElabDeclSet env
  let eqnInv  := (Lean.Meta.eqnsExt.getState env).mapInv
  let mut result : Std.HashMap Name DeclOrigin := Std.HashMap.emptyWithCapacity names.size
  for name in names do
    result := result.insert name (collectOriginCore env elabSet eqnInv name)
  return result

end LeanGraph.Origin
