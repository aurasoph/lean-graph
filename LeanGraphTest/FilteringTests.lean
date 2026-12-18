/-
Copyright (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evan Wang
-/

import LeanGraph

/-!
# Filtering, Origin, and Graph Query Tests

Tests for:
- `FilterCommon.shouldIncludeConstant` with `privateToUserName` on `module`+`private` decls
- `Origin.collectOrigins` compact `DeclOrigin` flags & `is_tactic_object`
- `Query.commandSiblings` (nested `where` helpers, inductive/recursor groups, strict sort order)
- `Query.affectedModules` (reverse import closure in topological import order)
- `Query.buildReverseIndex` & `Query.bfs` (depth bounds, parent attribution, cycles)
- `Query.resolveUserName` & `buildPrivateNameIndex` / `resolveUserNameWith`
-/

namespace LeanGraphTest

open Lean
open LeanGraph.Types
open LeanGraph.Unified
open LeanGraph.Origin
open LeanGraph.Query

private def check (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"[FilteringTests] FAILED: {msg}")

private def testBfsAndReverseIndex (env : Environment) : IO Unit := do
  -- 1. Synthetic diamond + cycle BFS test
  let adj : Name → Array Name
    | `A => #[`B, `C]
    | `B => #[`D]
    | `C => #[`D]
    | `D => #[`E, `A]  -- cycle back to A
    | _  => #[]

  let d0 := bfs #[`A] adj (some 0)
  check (d0 == #[(`A, 0, none)]) s!"Unexpected depth-0 BFS: {repr d0}"

  let d1 := bfs #[`A] adj (some 1)
  check (d1 == #[(`A, 0, none), (`B, 1, some `A), (`C, 1, some `A)])
    s!"Unexpected depth-1 BFS: {repr d1}"

  let d2 := bfs #[`A] adj (some 2)
  check (d2.size == 4 && d2[3]! == (`D, 2, some `B))
    s!"Unexpected depth-2 BFS: {repr d2}"

  let full := bfs #[`A, `A] adj none  -- duplicate seed deduplicated
  check (full == #[(`A, 0, none), (`B, 1, some `A), (`C, 1, some `A), (`D, 2, some `B), (`E, 3, some `D)])
    s!"Unexpected full BFS: {repr full}"

  -- 2. buildReverseIndex on scoped Fixtures graph
  let modName := `LeanGraphTest.Fixtures
  let g := buildRawKernelGraph env { moduleFilter := some (· == modName) }
  let rev := buildReverseIndex g
  let some privHelper := resolveUserName env `LeanGraphTest.Fixtures.privHelper (some modName)
    | throw (IO.userError "Missing privHelper")
  let pubHelperUsers := rev[`LeanGraphTest.Fixtures.pubHelper]?.getD #[]
  check (pubHelperUsers.contains privHelper)
    s!"Expected privHelper in reverse index of pubHelper, got {pubHelperUsers}"
  check (pubHelperUsers.contains `LeanGraphTest.Fixtures.pubThm)
    s!"Expected pubThm in reverse index of pubHelper, got {pubHelperUsers}"

  -- No duplicate entries in reverse index even if referenced in both sig and value
  let mut seen : NameSet := {}
  for u in pubHelperUsers do
    check (!seen.contains u) s!"Duplicate reverse edge for {u}"
    seen := seen.insert u

  -- BFS through reverse index from pubHelper reaches pubThm at depth 1
  let reached := bfs #[`LeanGraphTest.Fixtures.pubHelper] (fun n => rev[n]?.getD #[]) (some 2)
  check (reached.any fun (n, depth, parent?) =>
    n == `LeanGraphTest.Fixtures.pubThm && depth == 1 && parent? == some `LeanGraphTest.Fixtures.pubHelper)
    s!"Expected pubThm at depth 1 from pubHelper in reverse BFS"

private def testCommandSiblingsSynthetic (env : Environment) : IO Unit := do
  -- Construct synthetic DeclOrigin map with intentionally unsorted & equal-start ranges
  -- to exercise the strict comparator in `Array.qsort` and range containment logic.
  -- Reuse real names in `LeanGraphTest.Fixtures` so `env.moduleOf?` resolves them to one module.
  let nOuter := `LeanGraphTest.Fixtures.pubHelper
  let nInner := `LeanGraphTest.Fixtures.withWhere
  let nTwin  := `LeanGraphTest.Fixtures.pubThm
  let nSep   := `LeanGraphTest.Fixtures.Point
  let mut origins : Std.HashMap Name DeclOrigin := {}
  -- Put inner BEFORE outer and twin BEFORE outer to force sorting
  origins := origins.insert nInner { range? := some { startLine := 11, startCol := 2, endLine := 12, endCol := 10 } }
  origins := origins.insert nSep   { range? := some { startLine := 20, startCol := 0, endLine := 25, endCol := 5 } }
  origins := origins.insert nTwin  { range? := some { startLine := 10, startCol := 0, endLine := 15, endCol := 0 } }
  origins := origins.insert nOuter { range? := some { startLine := 10, startCol := 0, endLine := 15, endCol := 0 } }
  let sibs := commandSiblings env origins #[nInner, nSep, nTwin, nOuter]
  let outerGroup := sibs[nOuter]?.getD #[]
  check (outerGroup.size == 3 && outerGroup.contains nOuter && outerGroup.contains nInner && outerGroup.contains nTwin)
    s!"Expected [outer, twin, inner] grouped together, got {outerGroup}"
  check (sibs[nSep]?.isNone)
    s!"Separate command nSep should not have siblings, got {sibs[nSep]?}"

/-- Run filtering, DeclOrigin, commandSiblings, affectedModules, BFS, and resolveUserName tests. -/
def runFilteringTests (env : Environment) : IO Unit := do
  let modName := `LeanGraphTest.Fixtures
  let g := buildRawKernelGraph env { moduleFilter := some (· == modName) }
  let names := g.nodes.toArray

  -- 1. resolveUserName + buildPrivateNameIndex / resolveUserNameWith
  let privIdx := buildPrivateNameIndex env
  check (resolveUserName env `LeanGraphTest.Fixtures.pubHelper == some `LeanGraphTest.Fixtures.pubHelper)
    "resolveUserName on public name"
  let some privHelper := resolveUserName env `LeanGraphTest.Fixtures.privHelper
    | throw (IO.userError "resolveUserName failed on privHelper (no module hint)")
  check (isPrivateName privHelper && privateToUserName privHelper == `LeanGraphTest.Fixtures.privHelper)
    s!"Unexpected resolved privHelper: {privHelper}"
  check (resolveUserName env `LeanGraphTest.Fixtures.privHelper (some modName) == some privHelper)
    "resolveUserName with module hint must match"
  check (resolveUserNameWith env privIdx `LeanGraphTest.Fixtures.privHelper (some modName) == some privHelper)
    "resolveUserNameWith must match resolveUserName"
  check (resolveUserName env `LeanGraphTest.Fixtures.doesNotExist == none)
    "resolveUserName on missing name must return none"

  -- 2. FilterCommon.shouldIncludeConstant private-awareness
  check (Lean.Environment.shouldIncludeConstant env `LeanGraphTest.Fixtures.pubHelper false)
    "pubHelper should be included"
  check (Lean.Environment.shouldIncludeConstant env privHelper false)
    s!"Private user declaration {privHelper} must NOT be dropped by isInternalDetail"
  check (!Lean.Environment.shouldIncludeConstant env (Name.mkStr privHelper "_proof_1") false)
    "Private internal _proof_1 must still be excluded"
  check (!Lean.Environment.shouldIncludeConstant env `LeanGraphTest.Fixtures.Point.x false)
    "Structure projection Point.x should be excluded from readable filter"
  check (!Lean.Environment.shouldIncludeConstant env `LeanGraphTest.Fixtures.Tree.rec false)
    "Recursor Tree.rec should be excluded from readable filter"

  -- 3. DeclOrigin compact flags & zero-Json collection
  let origins := collectOrigins env names
  let some oPub := origins[`LeanGraphTest.Fixtures.pubHelper]?
    | throw (IO.userError "Missing origin for pubHelper")
  check (oPub.userWritten && !oPub.generated && !oPub.isPrivate && !oPub.isInstance &&
          !oPub.isProjection && !oPub.isTacticOrSyntax && oPub.range?.isSome)
    s!"Unexpected pubHelper origin: {repr oPub}"

  let some oPriv := origins[privHelper]?
    | throw (IO.userError "Missing origin for privHelper")
  check (oPriv.userWritten && !oPriv.generated && oPriv.isPrivate && oPriv.range?.isSome)
    s!"Unexpected privHelper origin: {repr oPriv}"

  let some oPoint := origins[`LeanGraphTest.Fixtures.Point]?
    | throw (IO.userError "Missing origin for Point")
  check (oPoint.projections.contains `LeanGraphTest.Fixtures.Point.x &&
          oPoint.projections.contains `LeanGraphTest.Fixtures.Point.y)
    s!"Expected Point projections [x, y], got {oPoint.projections}"

  let some oProj := origins[`LeanGraphTest.Fixtures.Point.x]?
    | throw (IO.userError "Missing origin for Point.x")
  check oProj.isProjection s!"Expected Point.x.isProjection, got {repr oProj}"

  let some oInst := origins[`LeanGraphTest.Fixtures.instHasWeightPoint]?
    | throw (IO.userError "Missing origin for instHasWeightPoint")
  check oInst.isInstance s!"Expected instHasWeightPoint.isInstance, got {repr oInst}"

  let some oRec := origins[`LeanGraphTest.Fixtures.Tree.rec]?
    | throw (IO.userError "Missing origin for Tree.rec")
  check (oRec.generated && !oRec.userWritten && oRec.range?.isSome)
    s!"Expected Tree.rec generated with inherited range, got {repr oRec}"

  let some oMeta := origins[`LeanGraphTest.Fixtures.sampleMetaFn]?
    | throw (IO.userError "Missing origin for sampleMetaFn")
  check oMeta.isTacticOrSyntax s!"Expected sampleMetaFn.isTacticOrSyntax, got {repr oMeta}"

  let some oParser := origins[`LeanGraphTest.Fixtures.sampleParserDescr]?
    | throw (IO.userError "Missing origin for sampleParserDescr")
  check oParser.isTacticOrSyntax s!"Expected sampleParserDescr.isTacticOrSyntax, got {repr oParser}"

  -- Named `syntax` and `macro` declarations are tagged via ParserDescr & macroAttribute
  let hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1
  let some sampleSyntaxName := resolveUserName env `LeanGraphTest.Fixtures.sampleSyntax (some modName)
    | throw (IO.userError "Missing sampleSyntax fixture")
  let some oSyntax := origins[sampleSyntaxName]?
    | throw (IO.userError s!"Missing origin for {sampleSyntaxName}")
  check oSyntax.isTacticOrSyntax s!"Expected sampleSyntax.isTacticOrSyntax, got {repr oSyntax}"
  let elabSet := buildElabDeclSet env
  let hasMacroElab := names.any fun n =>
    hasSubstr n.toString "sampleMacro" && elabSet.contains n &&
    ((origins[n]?.map (·.isTacticOrSyntax)).getD false)
  check hasMacroElab "Expected `macro` declaration to appear in buildElabDeclSet and be tagged isTacticOrSyntax"

  -- 4. commandSiblings on real compiled Fixtures (where helper + inductive/recursor)
  let sibs := commandSiblings env origins names
  let withWhereGroup := sibs[`LeanGraphTest.Fixtures.withWhere]?.getD #[]
  check (withWhereGroup.size >= 2 &&
          withWhereGroup.any (fun n => n != `LeanGraphTest.Fixtures.withWhere && hasSubstr n.toString "withWhere"))
    s!"Expected withWhere to share commandSiblings with its `where` helper, got {withWhereGroup}"
  let treeGroup := sibs[`LeanGraphTest.Fixtures.Tree]?.getD #[]
  check (treeGroup.contains `LeanGraphTest.Fixtures.Tree &&
          treeGroup.contains `LeanGraphTest.Fixtures.Tree.rec)
    s!"Expected Tree and Tree.rec to be command siblings, got {treeGroup}"
  check (!(sibs[`LeanGraphTest.Fixtures.pubHelper]?.getD #[]).contains `LeanGraphTest.Fixtures.pubThm)
    "Separate commands pubHelper and pubThm must not be siblings"

  testCommandSiblingsSynthetic env

  -- 5. affectedModules (reverse import closure in topological import order)
  let affected := affectedModules env #[`LeanGraphTest.Used]
    (inScope := fun m => (`LeanGraphTest).isPrefixOf m)
  check (affected.contains `LeanGraphTest.Used)
    s!"Expected Used in affectedModules, got {affected}"
  check (affected.contains `LeanGraphTest.FileWithTransitiveImports)
    s!"Expected FileWithTransitiveImports in affectedModules, got {affected}"
  check (affected.contains `LeanGraphTest.AnotherFileWithTransitiveImports)
    s!"Expected AnotherFileWithTransitiveImports in affectedModules, got {affected}"
  let idxUsed := affected.idxOf? `LeanGraphTest.Used
  let idxFile := affected.idxOf? `LeanGraphTest.FileWithTransitiveImports
  let idxAnother := affected.idxOf? `LeanGraphTest.AnotherFileWithTransitiveImports
  check (idxUsed.getD 999 < idxFile.getD 0 && idxFile.getD 999 < idxAnother.getD 0)
    s!"affectedModules must be in topological import order, got {affected}"

  -- 6. buildReverseIndex & bfs
  testBfsAndReverseIndex env

  IO.println "✓ FilteringTests passed (private filtering, DeclOrigin, commandSiblings, affectedModules, reverse index, BFS, resolveUserName)"

end LeanGraphTest
