/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio

/-!
# Separate syntax for core and PolyFun verification tactics

Check that each name parses on its own, that an event needs a bridge before core can step
it and that transformer programs can use the same specifications through either import.
-/

public section

set_option experimental.vcgen true

open ENNReal OracleSpec OracleComp
open Lean.Order
open OracleComp.ProgramLogic
open scoped OracleComp.ProgramLogic Std.WP OracleComp.Lower

namespace VCVioTest.VCGenAmbiguity

universe u

/-- info: [Lean.Parser.Tactic.vcgen, pvcgen] -/
#guard_msgs in
open Lean in
run_cmd do
  let kinds ← ["vcgen", "pvcgen"].mapM fun src => do
    let .ok stx := Parser.runParserCategory (← getEnv) `tactic src
      | throwError "`{src}` does not parse as a tactic"
    pure stx.getKind
  logInfo m!"{kinds}"

/-- error: vcgen: could not determine the program type of the goal -/
#guard_msgs in
example : Pr{let b ← $ᵗ Bool}[(b || true) = true] = 1 := by
  vcgen

example : Pr{let b ← $ᵗ Bool}[(b || true) = true] = 1 := by
  simp only [pvcgen_structure, pvcgen_uniform]
  simp [wp_eval, pvcgen_finish]

variable {ι : Type u} {spec : OracleSpec ι} {α : Type}
  [OracleSpec.AnswerMeasure spec]

example (oa : OracleComp spec α) (post : Nat × α → Nat → ℝ≥0∞) :
    ⦃fun s => wp⟦oa⟧ (fun a => post (s, a) (s + 1))⦄
      (do
        let s ← (MonadStateOf.get : StateT Nat (OracleComp spec) Nat)
        MonadStateOf.set (s + 1)
        let a ← (MonadLift.monadLift oa : StateT Nat (OracleComp spec) α)
        pure (s, a))
    ⦃post⦄ := by
  pvcgen; simp [wp_norm, pvcgen_finish]

example (s' : Nat) (oa : OracleComp spec α) (post : α → Nat → ℝ≥0∞) :
    ⦃fun _ => wp⟦oa⟧ (fun a => post a s')⦄
      (do
        MonadStateOf.set s'
        MonadLift.monadLift oa : StateT Nat (OracleComp spec) α)
    ⦃post⦄ := by
  vcgen

end VCVioTest.VCGenAmbiguity
