/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.OneTime
public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.Oracle
public import VCVio.ProgramLogic.Unary.Cut

/-!
# One-time to multi-query IND-CPA, from cuts of the adversary

The left and the right challenge oracle answer the uniform-sampling queries alike, so they are two
readings of an adversary that differ only at its challenge queries. The cut of the adversary before
challenge query `k`, with the left oracle before the cut and the right oracle after it, is the
`k`-th hybrid between the two games when the query at the cut is answered right, and the next one
when it is answered left (`OracleComp.ProgramLogic.cutValue`).

`AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_of_cutValue` is the lift for any family of one-time
adversaries whose fixed-branch experiments are these cuts.
-/

public section

open MeasureTheory OracleSpec OracleComp ENNReal

/-- If `a₁` plus a finite sum equals `a₀` plus another finite sum, `a₀` and `a₁` differ by at most
the sum of the differences of the summands. -/
theorem ENNReal.absDiff_le_sum_absDiff_of_add_sum_eq {κ : Type*} (s : Finset κ) (a₀ a₁ : ℝ≥0∞)
    (e₀ e₁ : κ → ℝ≥0∞) (h : a₁ + ∑ i ∈ s, e₀ i = a₀ + ∑ i ∈ s, e₁ i)
    (h₀ : ∀ i ∈ s, e₀ i ≠ ⊤) (h₁ : ∀ i ∈ s, e₁ i ≠ ⊤) :
    ENNReal.absDiff a₀ a₁ ≤ ∑ i ∈ s, ENNReal.absDiff (e₀ i) (e₁ i) := by
  have hsum₀ : ∑ i ∈ s, e₀ i ≠ ⊤ := ENNReal.sum_ne_top.2 h₀
  have hsum₁ : ∑ i ∈ s, e₁ i ≠ ⊤ := ENNReal.sum_ne_top.2 h₁
  have hle₀ : ∑ i ∈ s, e₀ i ≤ ∑ i ∈ s, e₁ i + ∑ i ∈ s, ENNReal.absDiff (e₀ i) (e₁ i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (ENNReal.absDiff_le_iff.1 le_rfl).1
  have hle₁ : ∑ i ∈ s, e₁ i ≤ ∑ i ∈ s, e₀ i + ∑ i ∈ s, ENNReal.absDiff (e₀ i) (e₁ i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (ENNReal.absDiff_le_iff.1 le_rfl).2
  refine ENNReal.absDiff_le_iff.2 ⟨?_, ?_⟩
  · refine (ENNReal.add_le_add_iff_right hsum₁).1 ?_
    calc a₀ + ∑ i ∈ s, e₁ i = a₁ + ∑ i ∈ s, e₀ i := h.symm
      _ ≤ a₁ + (∑ i ∈ s, e₁ i + ∑ i ∈ s, ENNReal.absDiff (e₀ i) (e₁ i)) := by gcongr
      _ = a₁ + ∑ i ∈ s, ENNReal.absDiff (e₀ i) (e₁ i) + ∑ i ∈ s, e₁ i := by
        rw [add_assoc, add_comm (∑ i ∈ s, e₁ i)]
  · refine (ENNReal.add_le_add_iff_right hsum₀).1 ?_
    calc a₁ + ∑ i ∈ s, e₀ i = a₀ + ∑ i ∈ s, e₁ i := h
      _ ≤ a₀ + (∑ i ∈ s, e₀ i + ∑ i ∈ s, ENNReal.absDiff (e₀ i) (e₁ i)) := by gcongr
      _ = a₀ + ∑ i ∈ s, ENNReal.absDiff (e₀ i) (e₁ i) + ∑ i ∈ s, e₀ i := by
        rw [add_assoc, add_comm (∑ i ∈ s, e₀ i)]

namespace AsymmEncAlg

open OracleComp.ProgramLogic

variable {M PK SK C : Type} {encAlg' : AsymmEncAlg ProbComp M PK SK C}

/-- The mass of `true` under a computation is the expectation of its indicator. -/
theorem evalDist_singleton_true_eq_wp (oa : ProbComp Bool) :
    𝒟[oa] {true} = wp oa fun z => if z = true then 1 else 0 := by
  have h := prEvent_eq_evalDist oa (· = true) Measurable.of_discrete
  rw [← prEvent_eq_wp_indicator, h]
  congr 1

/-- The challenge queries of the IND-CPA oracle interface. -/
abbrev IND_CPA_isChallenge (t : ℕ ⊕ (M × M)) : Prop := t matches .inr _

/-- The IND-CPA oracle implementations at the two hidden bits answer the uniform-sampling
queries alike. -/
theorem IND_CPA_queryImpl_eq_of_not_challenge (pk : PK) (b b' : Bool) (t : ℕ ⊕ (M × M))
    (ht : ¬ IND_CPA_isChallenge t) :
    encAlg'.IND_CPA_queryImpl pk b t = encAlg'.IND_CPA_queryImpl pk b' t := by
  rcases t with tu | mm
  · rw [IND_CPA_queryImpl_apply_inl, IND_CPA_queryImpl_apply_inl]
  · exact absurd rfl ht

/-! ## The lift -/

theorem wp_indicator_true_ne_top (oa : ProbComp Bool) :
    wp oa (fun z => if z = true then (1 : ℝ≥0∞) else 0) ≠ ⊤ :=
  ne_top_of_le_ne_top one_ne_top
    ((wp_mono oa fun z => by split_ifs <;> simp).trans_eq (wp_const oa 1))

/-- One-time to multi-query lift for any family of one-time adversaries whose fixed-branch
experiments are, key by key, the cuts of the multi-query adversary before its challenge queries:
the multi-query advantage is at most the sum of their one-time advantages. -/
theorem IND_CPA_Advantage_le_sum_oneTime_of_cutValue (adversary : encAlg'.IND_CPA_Adversary)
    (q : ℕ) (hq : adversary.MakesAtMostQueries q)
    (step : ℕ → IND_CPA_OneTime_Adversary encAlg')
    (hstep : ∀ k b, wp (IND_CPA_OneTime_Experiment (step k) b)
        (fun z => if z = true then 1 else 0) =
      wp encAlg'.keygen fun x => cutValue (encAlg'.IND_CPA_queryImpl x.1 true)
        (encAlg'.IND_CPA_queryImpl x.1 b) (encAlg'.IND_CPA_queryImpl x.1 false)
        IND_CPA_isChallenge k (adversary x.1) fun z => if z = true then 1 else 0) :
    IND_CPA_Advantage (encAlg := encAlg') adversary ≤
      ∑ k ∈ Finset.range q, IND_CPA_OneTime_Advantage encAlg' ProbCompRuntime.probComp
        (step k) := by
  rw [IND_CPA_Advantage_eq_boolDist_LR]
  simp only [IND_CPA_OneTime_Advantage_eq_boolDist, Measure.boolDist,
    evalDist_singleton_true_eq_wp]
  refine ENNReal.absDiff_le_sum_absDiff_of_add_sum_eq _ _ _ _ _ ?_
    (fun k _ => wp_indicator_true_ne_top _) (fun k _ => wp_indicator_true_ne_top _)
  have hLR : ∀ b, wp (encAlg'.IND_CPA_LR_Experiment adversary b)
        (fun z => if z = true then (1 : ℝ≥0∞) else 0) =
      wp encAlg'.keygen fun x =>
        wp (simulateQ (encAlg'.IND_CPA_queryImpl x.1 b) (adversary x.1))
          fun z => if z = true then 1 else 0 := fun b => by
    unfold IND_CPA_LR_Experiment
    rw [wp_bind]
  simp only [hLR, hstep]
  rw [← wp_finsetSum, ← wp_finsetSum, ← wp_add, ← wp_add]
  exact congrArg (wp _) (funext fun x => wp_simulateQ_add_sum_cutValue IND_CPA_isChallenge _ _
    (fun t ht => IND_CPA_queryImpl_eq_of_not_challenge x.1 false true t ht) (adversary x.1) q
    (hq x.1) _)

end AsymmEncAlg
