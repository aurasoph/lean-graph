/-
Copyright (c) 2026 LeanGraph Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanGraph Contributors
-/
module

public import Lean.CoreM
import LeanGraph.Graph.FilterCommon

/-!
# Regression Tests for Filtering Logic

Verifies instance-name heuristics and private-aware internal-detail checks.
-/

namespace LeanGraphTest

open Lean

/-- Tests `Lean.Environment.isLikelyInstance` and private-aware `isInternalDetail`. -/
public def testFilteringAPIs : CoreM Unit := do
  let instNames : Array Name := #[
    `instBEqFloat32,
    `instInhabitedISize,
    `Foo.instNegUInt8,
    mkPrivateNameCore `Foo `instBar
  ]
  for name in instNames do
    unless Lean.Environment.isLikelyInstance name do
      throwError s!"Instance {name} should be detected by isLikelyInstance"

  let nonInstNames : Array Name := #[
    `List.map,
    `Nat.add,
    `String.length,
    mkPrivateNameCore `Foo `bar
  ]
  for name in nonInstNames do
    if Lean.Environment.isLikelyInstance name then
      throwError s!"Non-instance {name} should not be detected by isLikelyInstance"

  let testPrivateUser : Name := mkPrivateNameCore `Test `Something
  if (privateToUserName testPrivateUser).isInternalDetail then
    throwError "Private user declaration must not be treated as internal detail after privateToUserName"

  let testPrivateInternal : Name := mkPrivateNameCore `Test (`Something ++ `_proof_1)
  if !(privateToUserName testPrivateInternal).isInternalDetail then
    throwError "Private internal _proof_1 declaration must be detected as internal detail"

  if (`NormalFunction : Name).isInternalDetail then
    throwError "Normal declaration must not be treated as internal"

  IO.println "✓ RegressionTests passed (isLikelyInstance, private-aware isInternalDetail)"

end LeanGraphTest
