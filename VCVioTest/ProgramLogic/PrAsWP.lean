/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.ProgramLogic.Unary.WP.PrWP

/-!
# Event probabilities as weakest preconditions under the tactics

`PrW{…}[…]` is the weakest precondition of an event's indicator under the designated expectation
(`prWP`). Core `vcgen` steps such a goal once core's `Triple.iff` has made it a triple, with no
event lemma, and `pvcgen` closes the goals it closes in the `Pr{…}[…]` form.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal

namespace VCVioTest.ProgramLogic.PrAsWP

/-! ## The notation is a weakest precondition

These fail if `PrW{…}[…]` stops elaborating to `wp` of the indicator under the lower reading. -/

example (mx : ProbComp Prop) : PrW{let P ← mx}[P] = wp mx (fun P => 𝟙⟦P⟧) := rfl

example : PrW{let b ← $ᵗ Bool}[b = true] = wp ($ᵗ Bool) (fun b => 𝟙⟦b = true⟧) := rfl

/-! ## Core `vcgen` with no event lemma

These fail if core `vcgen` stops stepping the triple that `le_prWP_iff_triple` and
`prWP_eq_one_iff_triple` give, which happens when the designated reading of `OracleComp` no longer
unifies with the scoped lower reading that the oracle `@[spec]` rules are stated in. The control
`fail_if_success rw [prEvent_eq_wp]` checks that the goal holds no `prEvent` to lower. -/

example : (2⁻¹ : ℝ≥0∞) ≤ PrW{let b ← $ᵗ Bool}[b = true] := by
  fail_if_success rw [OracleComp.ProgramLogic.prEvent_eq_wp]
  rw [le_prWP_iff_triple]
  open scoped OracleComp.Lower in vcgen
  simp [Lean.Order.rel_eq_le, propInd]

example : PrW{let b ← $ᵗ Bool; let c ← $ᵗ Bool}[b = true ∨ c = c] = 1 := by
  rw [prWP_eq_one_iff_triple]
  open scoped OracleComp.Lower OracleComp.Lower.Pointwise in vcgen
  simp [Lean.Order.rel_eq_le, propInd]

/-! ## `pvcgen` on events written as weakest preconditions

These fail if `pvcgen` stops closing an event goal in the `PrW{…}[…]` form that it closes in the
`Pr{…}[…]` form. -/

example : (2⁻¹ : ℝ≥0∞) ≤ PrW{let b ← $ᵗ Bool}[b = true] := by
  pvcgen

example : PrW{let b ← $ᵗ Bool}[b = true] = 2⁻¹ := by
  pvcgen

example : PrW{let b ← $ᵗ Bool; let c ← $ᵗ Bool}[b = true ∨ c = c] = 1 := by
  pvcgen

example (n : ℕ) (m c : BitVec n) :
    PrW{let k ← $ᵗ BitVec n}[m ^^^ k = c] = (2 ^ n : ℝ≥0∞)⁻¹ := by
  pvcgen

example : (2⁻¹ * 2⁻¹ : ℝ≥0∞) ≤ PrW{let b ← $ᵗ Bool; let c ← $ᵗ Bool}[b = true ∧ c = true] := by
  pvcgen

end VCVioTest.ProgramLogic.PrAsWP
