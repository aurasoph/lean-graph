/-
Copyright (c) 2024 LeanGraph Contributors. All rights reserved.
Modifications (c) 2026 Evan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanGraph Contributors
-/
module

public import Lean.Environment
public import Lean.CoreM
public import LeanGraph.Types
import LeanGraph.Graph.FilterCommon

open Lean
open LeanGraph.Types

/-!
# Type Dependency Graph (Blueprint Mode)

Extracts dependency edges from type signatures with rich per-edge metadata:
- `position`: whether the dependency appears in the conclusion or a hypothesis
- `binderKind`: explicit / implicit / instance / strict (relevant for hypothesis deps)
- `appRole`: whether the constant is in function or argument position
- `viaProj`: whether the dependency was accessed through field projection
-/

namespace Lean.Environment

private structure SigCtx where
  position   : SigPosition  := .conclusion
  binderKind : BinderInfo   := .default
  appRole    : AppRole      := .arg
  viaProj    : Bool         := false
  deriving Inhabited

private def toBinderKind : BinderInfo → BinderKind
  | .default => .explicit | .implicit => .implicit
  | .strictImplicit => .strictImplicit | .instImplicit => .instImplicit

private def SigCtx.meta (ctx : SigCtx) : SigEdgeMeta :=
  { position := ctx.position, binderKind := toBinderKind ctx.binderKind,
    appRole := ctx.appRole, viaProj := ctx.viaProj }

private def SigCtx.pack (ctx : SigCtx) : UInt8 :=
  let p : UInt8 := match ctx.position with | .hyp => 0 | .conclusion => 1
  let b : UInt8 := match ctx.binderKind with
    | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
  let r : UInt8 := match ctx.appRole with | .fn => 0 | .arg => 1
  let v : UInt8 := if ctx.viaProj then 1 else 0
  p ||| (b <<< 1) ||| (r <<< 3) ||| (v <<< 4)

private def recordDep (name : Name) (ctx : SigCtx)
    (acc : NameMap SigEdgeMeta) : NameMap SigEdgeMeta :=
  acc.alter name fun
    | none          => some ctx.meta
    | some existing => some (existing.merge ctx.meta)

/--
Walk `root` collecting all referenced constants with per-edge signature metadata.
Memoizes visited `(Expr, SigCtx.pack)` states so DAG-shared expressions (common
in Mathlib) are visited linearly rather than exponentially.
-/
private def collectDeps (root : Expr) : NameMap SigEdgeMeta := Id.run do
  let mut visited : Std.HashSet (Expr × UInt8) := {}
  let mut acc : NameMap SigEdgeMeta := {}
  let mut stack : Array (Expr × SigCtx) := #[(root, {})]
  while !stack.isEmpty do
    let some (e, ctx) := stack.back? | break
    stack := stack.pop
    match e with
    | .const name _ =>
      acc := recordDep name ctx acc
    | .bvar _ | .fvar _ | .sort _ | .lit _ | .mvar _ =>
      continue
    | _ =>
      let (seen, visited') := visited.containsThenInsert (e, ctx.pack)
      visited := visited'
      if seen then
        continue
      match e with
      | .forallE _ dom body bi =>
        let hypCtx : SigCtx :=
          { position := .hyp, binderKind := bi, appRole := .arg, viaProj := ctx.viaProj }
        let bodyCtx : SigCtx := { ctx with position := .conclusion }
        stack := stack.push (body, bodyCtx)
        stack := stack.push (dom, hypCtx)
      | .app fn arg =>
        stack := stack.push (arg, { ctx with appRole := .arg })
        stack := stack.push (fn, { ctx with appRole := .fn })
      | .proj typeName _ struct =>
        let projCtx : SigCtx := { ctx with viaProj := true }
        acc := recordDep typeName projCtx acc
        stack := stack.push (struct, projCtx)
      | .lam _ dom body _ =>
        stack := stack.push (body, ctx)
        stack := stack.push (dom, ctx)
      | .letE _ t v body _ =>
        stack := stack.push (body, ctx)
        stack := stack.push (v, ctx)
        stack := stack.push (t, ctx)
      | .mdata _ inner =>
        stack := stack.push (inner, ctx)
      | _ => pure ()
  return acc

/-- Raw type/signature dependencies of an arbitrary `Expr`, with per-edge metadata. -/
public def rawSigEdgesExpr (e : Expr) : Array (Name × SigEdgeMeta) :=
  (collectDeps e).foldl (init := #[]) fun acc name em => acc.push (name, em)

/-- Raw type/signature dependencies of a constant: every constant appearing in its
type, with per-edge metadata, no filtering and no parent-redirect. -/
public def rawSigEdges (info : ConstantInfo) : Array (Name × SigEdgeMeta) :=
  rawSigEdgesExpr info.type

/-- Fast raw signature dependency names without per-edge metadata. -/
public def rawSigNames (info : ConstantInfo) : Array Name :=
  info.type.getUsedConstants

/-- Post-pass filter over raw signature edges: drop constants that fail the
inclusion check, redirecting each to its meaningful parent when one is included. -/
public def filterSigEdges (env : Environment) (edges : Array (Name × SigEdgeMeta))
    (includeAll : Bool) : Array (Name × SigEdgeMeta) := Id.run do
  let mut result : Array (Name × SigEdgeMeta) := #[]
  let mut seen : Std.HashSet Name := {}
  for (name, em) in edges do
    if seen.contains name then continue
    if shouldIncludeConstant env name includeAll then
      result := result.push (name, em)
      seen := seen.insert name
    else
      let parent := getParentDeclaration env name
      if parent != name && env.contains parent &&
         shouldIncludeConstant env parent includeAll &&
         !seen.contains parent then
        result := result.push (parent, em)
        seen := seen.insert parent
  return result

/-- Builds the filtered type-signature dependency graph for all included declarations in `env`. -/
public def typeDepsGraph (env : Environment) (includeAll : Bool := false) :
    CoreM (NameMap (Array (Name × SigEdgeMeta))) :=
  return env.constants.fold (init := {}) fun graph name info =>
    if shouldIncludeConstant env name includeAll then
      graph.insert name (filterSigEdges env (rawSigEdges info) includeAll)
    else
      graph

end Lean.Environment
