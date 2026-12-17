/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import Mathlib.Data.ZMod.Defs

/-!
# Bijections and bad events in probability calculations

The `pvcgen_finish` set reindexes a sum along a bijection (`reindexSum`, `reindexTsum`).
A bound up to a bad event follows by comparing the postconditions or by providing the event to
`prEvent_le_prEvent_add_prEvent_of_imp`.
-/

public section

set_option experimental.vcgen true

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.PvcgenBijection

/-! ## Reindexing a finite sum

Each positive example fails if the simproc loses the way it proves its bijection: an
involution, a group translation, an equivalence or a hypothesis. The negative examples fail if it
reindexes along a map it has not proved bijective, or abstracts a subterm while the index still
occurs outside it. -/

example (n : ℕ) (m : BitVec n) (post : BitVec n → ℝ≥0∞) :
    ∑ x, post (m ^^^ x) = ∑ x, post x := by
  simp only [↓reindexSum]

example (q : ℕ) [NeZero q] (a : ZMod q) (post : ZMod q → ℝ≥0∞) :
    ∑ x, post (a + x) = ∑ x, post x := by
  simp only [↓reindexSum]

example (n : ℕ) (a : Fin (n + 1)) (post : Fin (n + 1) → ℝ≥0∞) :
    ∑ x, post (x - a) = ∑ x, post x := by
  simp only [↓reindexSum]

example {α : Type} [Fintype α] (e : α ≃ α) (post : α → ℝ≥0∞) :
    ∑ x, post (e x) = ∑ x, post x := by
  simp only [↓reindexSum]

example {α : Type} [Fintype α] (f : α → α) (hf : Function.Bijective f) (post : α → ℝ≥0∞) :
    ∑ x, post (f x) = ∑ x, post x := by
  simp only [↓reindexSum]

example {α : Type} (e : α ≃ α) (post : α → ℝ≥0∞) :
    ∑' x, post (e x) = ∑' x, post x := by
  simp only [↓reindexTsum]

example {α : Type} [Fintype α] (f : α → α) (post : α → ℝ≥0∞) :
    ∑ x, post (f x) = ∑ x, post (f x) + 0 := by
  fail_if_success simp only [↓reindexSum]
  rw [add_zero]

example (n : ℕ) (m : BitVec n) (post : BitVec n → BitVec n → ℝ≥0∞) :
    ∑ x, post (m ^^^ x) x = ∑ x, post (m ^^^ x) x + 0 := by
  fail_if_success simp only [↓reindexSum]
  rw [add_zero]

/-! ## Transport through `pvcgen_finish`

The `pvcgen_finish` set reindexes the average of any uniform draw, including a draw
expressed using a `tsum`. -/

example (n : ℕ) (j c : Fin (n + 1)) :
    Pr{let i ← $[0..n]}[i + j = c] = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [wp_eval, pvcgen_finish]

example {α : Type} [SampleableType α] (f : α → α) (hf : Function.Bijective f) (p : α → Prop) :
    Pr{let k ← $ᵗ α}[p (f k)] = Pr{let k ← $ᵗ α}[p k] := by
  simp [wp_eval, pvcgen_finish]

/-! ## Up to bad

Name the exceptional event in the probability inequality. A pointwise comparison
can also close directly when all the information is in the postconditions. -/

example {α : Type} [SampleableType α] [Fintype α] (x₀ : α) (f g : α → Bool)
    (h : ∀ x, x ≠ x₀ → f x = g x) :
    Pr{let x ← $ᵗ α}[f x = true] ≤ Pr{let x ← $ᵗ α}[g x = true] + Pr{let x ← $ᵗ α}[x = x₀] := by
  apply prEvent_le_prEvent_add_prEvent_of_imp
  intro x hx hne
  rwa [← h x hne]

example {α : Type} (oa : ProbComp α) (bad p q : α → Prop) (h : ∀ x, ¬ bad x → p x → q x) :
    Pr{let x ← oa}[p x] ≤ Pr{let x ← oa}[q x] + Pr{let x ← oa}[bad x] := by
  exact prEvent_le_prEvent_add_prEvent_of_imp oa fun x hx hn => h x hn hx

example {α : Type} (oa : ProbComp α) (p q A bad : α → Prop) (ε : ℝ≥0∞)
    (_h₁ : ∀ x, A x → p x → q x) (h₂ : ∀ x, ¬ bad x → p x → q x)
    (hε : Pr{let x ← oa}[bad x] ≤ ε) :
    Pr{let x ← oa}[p x] ≤ Pr{let x ← oa}[q x] + ε := by
  exact (prEvent_le_prEvent_add_prEvent_of_imp oa (r := bad)
    (fun x hx hn => h₂ x hn hx)).trans (add_le_add le_rfl hε)

end VCVioTest.ProgramLogic.PvcgenBijection
