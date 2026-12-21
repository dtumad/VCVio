/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.OneTime
public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.CutLift
public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.GenericLift

/-!
# One-time IND-CPA checks for public-key encryption

A toy scheme on `Bool` sends the message in the clear. The adversary that chooses `true` and
`false` and outputs the ciphertext has one-time advantage `1`: the branch that encrypts the first
message returns `true` and the other `false`, at distance `1` with no factor of two. It is not
admissible when the leakage is the message itself; every adversary is admissible for a constant
leakage. An adversary admissible for the identity leakage chooses equal messages, so the two
branches agree and its advantage is `0` against every scheme.
-/

public section

open OracleComp ENNReal MeasureTheory AsymmEncAlg

namespace AsymmEncOneTimeTest

/-- A scheme that ignores its keys and sends the message in the clear. -/
@[expose]
def clear : AsymmEncAlg ProbComp Bool Unit Unit Bool where
  keygen := pure ((), ())
  encrypt _ msg := pure msg
  decrypt _ c := pure (some c)

/-- Chooses `true` and `false` and outputs the ciphertext. -/
@[expose]
def echo : IND_CPA_OneTime_Adversary clear where
  State := Unit
  chooseMessages _ := pure (true, false, ())
  distinguish _ c := pure c

/-- The branch at `true` encrypts the first message. -/
example (b : Bool) : IND_CPA_OneTime_Experiment echo b = pure b := by
  cases b <;> simp [IND_CPA_OneTime_Experiment, echo, clear]

/-- Against the scheme that sends the message in the clear, `echo` has advantage `1`. -/
theorem clear_advantage_echo :
    IND_CPA_OneTime_Advantage clear ProbCompRuntime.probComp echo = 1 := by
  rw [IND_CPA_OneTime_Advantage_eq_boolDist]
  simp [IND_CPA_OneTime_Experiment, echo, clear, Measure.boolDist]

/-- `echo` chooses messages that differ, so it is not admissible when the leakage is the message
itself. -/
example : ¬ echo.IsAdmissible id := fun h =>
  Bool.true_eq_false_eq_False (h () (true, false, ()) (by simp [echo]; rfl))

/-- Every adversary is admissible for a constant leakage. -/
example (adv : IND_CPA_OneTime_Adversary clear) : adv.IsAdmissible fun _ => () :=
  fun _ _ _ => rfl

/-- An adversary admissible for the identity leakage has advantage `0` against every scheme. -/
theorem advantage_eq_zero_of_isAdmissible_id {M PK SK C : Type}
    {encAlg : AsymmEncAlg ProbComp M PK SK C} (adv : IND_CPA_OneTime_Adversary encAlg)
    (h : adv.IsAdmissible id) :
    IND_CPA_OneTime_Advantage encAlg ProbCompRuntime.probComp adv = 0 := by
  have hexp : IND_CPA_OneTime_Experiment adv true =ᵈ IND_CPA_OneTime_Experiment adv false := by
    unfold IND_CPA_OneTime_Experiment
    refine EvalDistEq.bind_right _ fun ⟨pk, _⟩ =>
      OracleComp.EvalDistEq.bind_congr_of_support _ fun ⟨m₁, m₂, _⟩ hz => ?_
    have hm : m₁ = m₂ := h pk _ hz
    simp [hm]
  rw [IND_CPA_OneTime_Advantage_eq_boolDist, hexp.evalDist_eq]
  simp [Measure.boolDist]

end AsymmEncOneTimeTest

/-! ## The generic step adversary through program cuts

This checks the lift against the independently defined, counter-based step adversary.
The equality holds for each key and challenge branch. -/

open MeasureTheory OracleSpec OracleComp ENNReal

namespace VCVioTest.CutLift

open AsymmEncAlg

open OracleComp.ProgramLogic

variable {M PK SK C : Type} {encAlg' : AsymmEncAlg ProbComp M PK SK C}

/-! ## The step adversary's experiment is a cut -/

/-- The value of the second phase of the step adversary at the challenge branch `b`, as a
function of the result of its prefix simulation. -/
noncomputable def IND_CPA_stepValue (pk : PK) (b : Bool) {α : Type} (post : α → ℝ≥0∞) :
    IND_CPA_StepResult (encAlg' := encAlg') α → ℝ≥0∞
  | .done a => post a
  | .paused mm cont => wp (encAlg'.encrypt pk (if b then mm.1 else mm.2)) fun c =>
      wp (simulateQ (encAlg'.IND_CPA_queryImpl pk false) (cont c)) post

/-- The prefix simulation of the step adversary from a count `n ≤ k`, followed by its second
phase, is the cut of the computation before challenge query `k - n`: the left oracle before the
cut, the branch `b` at it, and the right oracle after it. -/
theorem wp_IND_CPA_stepPrefix_run (pk : PK) (k : ℕ) (b : Bool) {α : Type} (post : α → ℝ≥0∞)
    (oa : OracleComp encAlg'.IND_CPA_oracleSpec α) (n : ℕ) (hn : n ≤ k) :
    wp ((IND_CPA_stepPrefix (encAlg' := encAlg') pk k oa).run n)
        (fun z => IND_CPA_stepValue pk b post z.1) =
      cutValue (encAlg'.IND_CPA_queryImpl pk true) (encAlg'.IND_CPA_queryImpl pk b)
        (encAlg'.IND_CPA_queryImpl pk false) IND_CPA_isChallenge (k - n) oa post := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a =>
      change wp (pure (IND_CPA_StepResult.done a, n)) _ = _
      rw [wp_pure, cutValue_pure]
      rfl
  | query_bind t oa ih =>
      rcases t with tu | mm
      · rw [cutValue_query_bind_of_not _ _ _ IND_CPA_isChallenge (t := Sum.inl tu)
          (fun h => Bool.false_ne_true h)]
        change wp ((liftM (unifSpec.query tu) : ProbComp (unifSpec.Range tu)) >>= fun u =>
          (IND_CPA_stepPrefix (encAlg' := encAlg') pk k (oa u)).run n) _ = _
        rw [wp_bind, IND_CPA_queryImpl_apply_inl]
        exact congrArg (wp _) (funext fun u => ih u n hn)
      · change wp (if n < k then encAlg'.encrypt pk mm.1 >>= fun c =>
            (IND_CPA_stepPrefix (encAlg' := encAlg') pk k (oa c)).run (n + 1)
          else pure (.paused mm oa, n)) _ = _
        by_cases hlt : n < k
        · obtain ⟨j, hj⟩ : ∃ j, k - n = j + 1 := ⟨k - n - 1, by omega⟩
          obtain rfl : j = k - (n + 1) := by omega
          rw [hj, cutValue_query_bind_succ _ _ _ IND_CPA_isChallenge (t := Sum.inr mm) rfl,
            ite_eq_left hlt, wp_bind]
          exact congrArg (wp _) (funext fun c => ih c (n + 1) hlt)
        · obtain rfl : n = k := by omega
          rw [Nat.sub_self,
            cutValue_query_bind_zero _ _ _ IND_CPA_isChallenge (t := Sum.inr mm) rfl,
            ite_eq_right hlt, wp_pure]
          rfl

/-- The fixed-branch one-time experiment of the step adversary at index `k` is, key by key, the
cut of the multi-query adversary before challenge query `k`. -/
theorem wp_IND_CPA_OneTime_Experiment_stepAdversary [Inhabited M]
    (adversary : encAlg'.IND_CPA_Adversary) (k : ℕ) (b : Bool) (post : Bool → ℝ≥0∞) :
    wp (IND_CPA_OneTime_Experiment (IND_CPA_stepAdversary (encAlg' := encAlg') adversary k) b)
        post =
      wp encAlg'.keygen fun x => cutValue (encAlg'.IND_CPA_queryImpl x.1 true)
        (encAlg'.IND_CPA_queryImpl x.1 b) (encAlg'.IND_CPA_queryImpl x.1 false)
        IND_CPA_isChallenge k (adversary x.1) post := by
  unfold IND_CPA_OneTime_Experiment
  rw [wp_bind]
  refine congrArg (wp _) (funext fun ⟨pk, sk⟩ => ?_)
  have h := wp_IND_CPA_stepPrefix_run pk k b post (adversary pk) 0 (Nat.zero_le k)
  rw [Nat.sub_zero] at h
  rw [← h]
  simp only [IND_CPA_stepAdversary, StateT.run'_eq, wp_bind, wp_map, bind_assoc]
  refine congrArg (wp _) (funext fun ⟨res, n⟩ => ?_)
  cases res <;> simp [IND_CPA_stepValue]

/-! ## The lift -/

/-- One-time to multi-query lift: the IND-CPA advantage of an adversary making at most `q`
challenge queries is at most the sum over `k < q` of the one-time advantages of the step
adversaries `IND_CPA_stepAdversary adversary k`. -/
theorem IND_CPA_Advantage_le_sum_oneTime_stepAdversary_of_cuts [Inhabited M]
    (adversary : encAlg'.IND_CPA_Adversary) (q : ℕ)
    (hq : adversary.MakesAtMostQueries q) :
    IND_CPA_Advantage (encAlg := encAlg') adversary ≤
      ∑ k ∈ Finset.range q, IND_CPA_OneTime_Advantage encAlg' ProbCompRuntime.probComp
        (IND_CPA_stepAdversary (encAlg' := encAlg') adversary k) :=
  IND_CPA_Advantage_le_sum_oneTime_of_cutValue adversary q hq _ fun k b =>
    wp_IND_CPA_OneTime_Experiment_stepAdversary adversary k b _

example : type_of% @AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_stepAdversary :=
  @IND_CPA_Advantage_le_sum_oneTime_stepAdversary_of_cuts

end VCVioTest.CutLift
