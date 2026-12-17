/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
meta import VCVio.ProgramLogic.Tactics.Unary.Pvcgen

/-!
# Unary verification and evaluation

A core specification can leave verification conditions. A calculation can instead use
the equations in `wp_eval`. The examples cover local rules, bind cuts, pointwise bounds,
loop invariants, replay suggestions and the cost of simplifying a probability goal.
-/

public section

set_option experimental.vcgen true

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal

namespace VCVioTest.ProgramLogic.VCGenCoreDelegation

example : Pr{let b ← $ᵗ Bool}[(b || true) = true] = 1 := by
  simp only [pvcgen_structure, pvcgen_uniform]
  simp [wp_eval, pvcgen_finish]

example : Pr{let b ← $ᵗ Bool; let c ← $ᵗ Bool}[(b || c || true) = true] = 1 := by
  simp

example : (1 : ℝ≥0∞) ≤ Pr{let b ← $ᵗ Bool; let c ← $ᵗ Bool}[(b || c || true) = true] := by
  simp

example (n : ℕ) : Pr{let i ← $[0..n]; let b ← $ᵗ Bool}[i.val ≤ n ∨ b = true] = 1 := by
  simp [wp_eval, pvcgen_finish]

example :
    Pr{let b ← $ᵗ Bool
       let c ← (match b with | true => pure false | false => $ᵗ Bool : ProbComp Bool)}[
        (c || true) = true] = 1 := by
  simp [wp_eval]

example : (4⁻¹ : ℝ≥0∞) ≤ Pr{let b ← $ᵗ Bool; let c ← $ᵗ Bool}[(b && c) = true] := by
  simp only [wp_eval]
  norm_num [pvcgen_finish, ENNReal.div_eq_inv_mul, ← ENNReal.mul_inv]
variable {ι : Type} {spec : OracleSpec ι} [OracleSpec.AnswerMeasure spec]

example (t : spec.Domain) (p : spec.Range t → spec.Range t → Prop) (hp : ∀ u v, p u v) :
    Pr{let u ← (query t : OracleComp spec _)
       let v ← (query t : OracleComp spec _)}[p u v] = 1 := by
  simp_all [wp_eval, pvcgen_finish]

example {oa : OracleComp spec ι} {f : ι → OracleComp spec Bool}
    {pre : ℝ≥0∞} {cut : ι → ℝ≥0∞} {post : Bool → ℝ≥0∞}
    (hoa : Triple pre oa cut) (hob : ∀ x, Triple (cut x) (f x) post) :
    Triple pre (oa >>= f) post := by
  vcstep
  vcstep with hoa
  vcstep with hob

section

open scoped OracleComp.ProgramLogic Std.WP OracleComp.Lower

attribute [-simp] ExpectationWP.Lower.wp_const_of_oracle in
example {α : Type} (oa : OracleComp spec α) (n : ℕ) (I : ℝ≥0∞) :
    ⦃ I ⦄ oa.replicate n ⦃ fun _ => I ⦄ := by
  simp only [wp_eval]
  simp [pvcgen_finish]

end

/-! ## Sums of specifications

Events and support statements about queries to a sum `spec₁ + spec₂` and about a summand's
computation brought in by the `SubSpec` coercion. `pvcgen` builds its triples from the program, so
their postconditions take the sum's answer type, at which core's query rules apply
(`VCVioTest/ProgramLogic/CoreVCGen.lean`). The tests fail when a route stops stepping a query at a
sum. -/

section Sum

/-- Uniform selection and a coin as two oracles. -/
abbrev UnifCoin : OracleSpec (ℕ ⊕ Unit) := unifSpec + coinSpec

theorem prEvent_sum_eq_one :
    Pr{let b ← (($ᵗ Bool : ProbComp Bool) : OracleComp UnifCoin Bool)
       let c ← (UnifCoin.query (Sum.inr ()) : OracleComp UnifCoin _)}[(b || c || true) = true] =
      1 := by
  simp

theorem le_prEvent_sum_query : (2⁻¹ : ℝ≥0∞) ≤
    Pr{let c ← (UnifCoin.query (Sum.inr ()) : OracleComp UnifCoin _)}[c = true] := by
  simp only [wp_eval]
  simp [pvcgen_finish]

theorem support_sum_query_ite : ∀ r ∈ support (do
      let i ← (UnifCoin.query (Sum.inl 3) : OracleComp UnifCoin _)
      let c ← (UnifCoin.query (Sum.inr ()) : OracleComp UnifCoin _)
      if c = true then pure i.val else pure 0), r ≤ 3 := by
  pvcgen; grind

theorem prEvent_sum_query_query_eq_one {κ κ' : Type} {spec₁ : OracleSpec κ}
    {spec₂ : OracleSpec κ'} [OracleSpec.AnswerMeasure spec₁] [OracleSpec.AnswerMeasure spec₂]
    (t : κ) (t' : κ') (p : spec₁.Range t → spec₂.Range t' → Prop) (hp : ∀ u v, p u v) :
    Pr{let u ← ((spec₁ + spec₂).query (Sum.inl t) : OracleComp (spec₁ + spec₂) _)
       let v ← ((spec₁ + spec₂).query (Sum.inr t') : OracleComp (spec₁ + spec₂) _)}[p u v] =
      1 := by
  simp_all [wp_eval, pvcgen_finish]

end Sum

/-! ## Triples in the necessary reading

A triple in the necessary reading goes to core `vcgen` as it stands, with the triples in the local
context as rules, through a state transformer too. The finish splits a conditional left in a
verification condition (`triple_pure_ite` fails without that split), and a hypothesis passed as an
argument stays a rule for core: `simp only [h] at *` would make it `True`
(`triple_pure_ite_arg` fails then). -/

section Necessary

open scoped Std.WP OracleComp.Necessary

theorem triple_query_query {κ : Type} {spec₁ : OracleSpec.{0, 0} κ} (t : spec₁.Domain)
    (p : spec₁.Range t → spec₁.Range t → Prop) (hp : ∀ u v, p u v) :
    ⦃ True ⦄ (do
      let u ← (query t : OracleComp spec₁ _)
      let v ← (query t : OracleComp spec₁ _)
      pure (u, v)) ⦃ fun uv => p uv.1 uv.2 ⦄ := by
  pvcgen; grind

theorem triple_pre_ite (n : ℕ) (P : Prop) (h : P → 3 ≤ n) :
    ⦃ P ⦄ (do
      let b ← $ᵗ Bool
      if b then pure 3 else pure 0 : ProbComp ℕ) ⦃ fun r => r ≤ n ⦄ := by
  pvcgen <;> grind

theorem triple_pure_ite (oa : ProbComp ℕ) (h : ⦃ True ⦄ oa ⦃ fun n => n < 5 ⦄) :
    ⦃ True ⦄ (do
      let n ← oa
      let b ← $ᵗ Bool
      pure (if b then n else 0)) ⦃ fun r => r < 5 ⦄ := by
  pvcgen; grind

theorem triple_pure_ite_arg (oa : ProbComp ℕ) (h : ⦃ True ⦄ oa ⦃ fun n => n < 5 ⦄) :
    ⦃ True ⦄ (do
      let n ← oa
      let b ← $ᵗ Bool
      pure (if b then n else 0)) ⦃ fun r => r < 5 ⦄ := by
  pvcgen [h]; grind

theorem triple_stateT : ⦃ fun n => n = 0 ⦄
    (do let b ← liftM ($ᵗ Bool); modify (· + 1); pure b : StateT ℕ ProbComp Bool)
    ⦃ fun _ n => n = 1 ⦄ := by
  pvcgen

end Necessary

/-! ## Event bounds and exact calculations -/

example : Pr{let b ← $ᵗ Bool; let c ← $ᵗ Bool}[(b || c || true) = true] = 1 := by
  simp

example : Pr{let b ← $ᵗ Bool}[b = true] = 2⁻¹ := by
  simp [wp_eval, pvcgen_finish]

example : Pr{let b ← $ᵗ Bool}[b = true] = 2⁻¹ := by
  fail_if_success pvcgen lower
  simp [wp_eval, pvcgen_finish]

example : Pr{let b ← $ᵗ Bool}[b = true] = 2⁻¹ := by
  simp [wp_eval, pvcgen_finish]

open scoped OracleComp.ProgramLogic Std.WP OracleComp.Lower in
example {α σ : Type} {f : σ → α → OracleComp spec σ} {l : List α} {s₀ : σ} {I : σ → ℝ≥0∞}
    (hstep : ∀ s x, x ∈ l → ⦃ I s ⦄ f s x ⦃ I ⦄) :
    ⦃ I s₀ ⦄ l.foldlM f s₀ ⦃ I ⦄ := by
  pvcgen inv (fun _ _ s => I s)
  grind

open scoped OracleComp.ProgramLogic Std.WP OracleComp.Lower in
example {α σ : Type} {f : σ → α → OracleComp spec σ} {l : List α} {s₀ : σ} {I : σ → ℝ≥0∞}
    (hstep : ∀ s x, x ∈ l → ⦃ I s ⦄ f s x ⦃ I ⦄) :
    ⦃ I s₀ ⦄ l.foldlM f s₀ ⦃ I ⦄ := by
  pvcgen triple inv (fun _ _ s => I s)
  grind

/-! ## Symmetry without rewriting hypotheses into each other -/

example {β : Type} (f : Bool → ProbComp β) (q : β → Prop) :
    Pr{let b ← $ᵗ Bool; let y ← f (!b)}[q y] = Pr{let b ← $ᵗ Bool; let y ← f b}[q y] := by
  simp [wp_eval, pvcgen_finish]

example {β : Type} (f : Bool → ProbComp β) (q : β → Prop) (_hf : ∀ b, f (!b) =ᵈ f b) :
    Pr{let b ← $ᵗ Bool; let y ← f (!b)}[q y] = Pr{let b ← $ᵗ Bool; let y ← f b}[q y] := by
  simp [wp_eval, pvcgen_finish]

example {β : Type} (f : Bool → ProbComp β) (q : β → Prop) (hf : ∀ b, f (!b) =ᵈ f b) :
    Pr{let b ← $ᵗ Bool; let y ← f (!b)}[q y] = Pr{let y ← f true}[q y] := by
  simp only [wp_eval]
  simp only [wp_to_prEvent]
  simp only [pvcgen_events] at hf
  have h : Pr{let y ← f false}[q y] = Pr{let y ← f true}[q y] := by
    simpa only [wp_to_prEvent, Bool.not_true] using hf true fun y => 𝟙⟦q y⟧
  rw [tsum_bool, Bool.not_false, Bool.not_true, h, Nat.card_eq_fintype_card, Fintype.card_bool,
    ← two_mul, Nat.cast_ofNat, mul_comm,
    ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

/-! ## Replay on a reducible triple and rejection of an unbridged event -/

/-- info: Try this:
  [apply] vcgen -errorOnMissingSpec -/
#guard_msgs in
open scoped OracleComp.Lower in
example : Triple 1 ($ᵗ Bool) (fun _ => 1) := by
  pvcgen?
  norm_num [wp_norm, pvcgen_finish, ENNReal.div_self]

example : Pr{let b ← $ᵗ Bool}[(b || true) = true] = 1 := by
  fail_if_success (set_option experimental.vcgen true in vcgen)
  simp only [pvcgen_structure, pvcgen_uniform]
  simp [wp_eval, pvcgen_finish]

/-! ## Existential witnesses by `grind` -/

example {α : Type} (oa : OracleComp spec α) (P : α → Prop) (x : α) (hx : x ∈ support oa)
    (h : ∀ y ∈ support oa, P y) : ∃ y ∈ support oa, P y := by
  grind

/-- `grind` evaluates the support of a query written `query t`
(`HasQuery.instOfMonadLift_query`, then `support_query`), so `u` is a witness. -/
example (t : spec.Domain) (P : spec.Range t → Prop) (u : spec.Range t) (hu : P u) :
    ∃ v ∈ support (query t : OracleComp spec _), P v := by
  grind

/-! ## Cost of rejecting unrelated goals and evaluating a finite average -/

set_option maxHeartbeats 1000 in
-- A cost guard: lowered from the default to about three times the measured cost.
example {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} {α : Type} (oa : OracleComp spec α)
    (n : ℕ) (h : IsTotalQueryBound oa n) (cache : spec.QueryCache) :
    IsTotalQueryBound ((simulateQ spec.cachingOracle oa).run cache) n := by
  fail_if_success pvcgen
  exact cachingOracle.isTotalQueryBound_run_simulateQ h cache

set_option maxHeartbeats 1500 in
-- A cost guard: lowered from the default to about three times the measured cost.
example : Pr{let b ← $ᵗ Bool}[b = true] = 2⁻¹ := by
  simp [wp_eval, pvcgen_finish]

end VCVioTest.ProgramLogic.VCGenCoreDelegation
