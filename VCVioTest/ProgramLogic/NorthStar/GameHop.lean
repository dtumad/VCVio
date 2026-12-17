/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics

/-!
# North star, tier 6: game hops

The steps between two games of a security proof, stated on events: two games identical until a
bad event, a subcomputation replaced by one equal in distribution, a uniform draw re-randomized
through a bijection, and one step of a hybrid argument.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.NorthStar.GameHop

/-- Identical until bad: two games on the same draw that differ only at `x₀` differ by at most
the probability of drawing `x₀`. -/
example {α : Type} [SampleableType α] [Fintype α] (x₀ : α) (f g : α → Bool)
    (h : ∀ x, x ≠ x₀ → f x = g x) :
    Pr{let x ← $ᵗ α}[f x = true] ≤
      Pr{let x ← $ᵗ α}[g x = true] + (Fintype.card α : ℝ≥0∞)⁻¹ := by
  refine (prEvent_le_prEvent_add_prEvent_of_imp _ (r := fun x => x = x₀) ?_).trans
    (add_le_add le_rfl ?_)
  · intro x hx hne
    rwa [← h x hne]
  · exact (SampleableType.prEvent_uniformSample_eq_singleton _).le

/-- A subcomputation equal in distribution may replace another. -/
example {α β : Type} (oa oa' : ProbComp α) (f : α → ProbComp β) (q : β → Prop)
    (h : oa =ᵈ oa') :
    Pr{let x ← oa; let y ← f x}[q y] = Pr{let x ← oa'; let y ← f x}[q y] := by
  simp only [pvcgen_events] at h
  simp only [pvcgen_structure, h]

/-- Re-randomizing a uniform key through `k ↦ m ^^^ k` changes no event. -/
example {β : Type} (n : ℕ) (m : BitVec n) (f : BitVec n → ProbComp β) (q : β → Prop) :
    Pr{let k ← $ᵗ BitVec n; let y ← f (m ^^^ k)}[q y] =
      Pr{let k ← $ᵗ BitVec n; let y ← f k}[q y] := by
  simp [wp_eval, pvcgen_finish]

/-- One hybrid step at a time: replacing two independent components by ones equal in
distribution, through the hybrid that has replaced only the first. -/
example {α β : Type} (oa oa' : ProbComp α) (ob ob' : ProbComp β) (r : α → β → Prop)
    (h₁ : oa =ᵈ oa') (h₂ : ob =ᵈ ob') :
    Pr{let x ← oa; let y ← ob}[r x y] = Pr{let x ← oa'; let y ← ob'}[r x y] := by
  simp only [pvcgen_events] at h₁ h₂
  simp only [pvcgen_structure, h₁, h₂]

end VCVioTest.ProgramLogic.NorthStar.GameHop
