/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Interop.Squirrel.ChainBound
public import Interop.Squirrel.ChainCost
public import Interop.Squirrel.Test.ChainModel
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Measure

/-!
# Concrete tests of the game bounds

In the perfect-table model the two G.PRF adversaries have zero advantage. The vector
contains only a name, so the message condition never fails. The bound for recovering
the hash reduces to a single point mass. The same statement follows in the logic.
The ratchet test checks both the guessed-index rounding and the independent query charge.
-/

public section

namespace Interop.Squirrel

open IPFunctor IPFunctor.ScopedSignature OracleComp

namespace PRFExamples

/-- From the public name `s`, the hash of the independent name `r` is secret. -/
theorem hash_valid :
    Valid (· = pmodel) (fun M => AdvClass.all M) (Γ := []) []
      (.nonDed (P.closeVec uw) (P.hashTerm (P.close (nmO Name.r))) (by decide)) := by
  let d := inst.hashSecrecy (enc := fun _ => False) (prf := (· = .gprf inst))
    (R := fun _ => True) (Θ := [psiH]) inst_syntactic trivial (by decide) rfl rfl
    (.ax List.mem_cons_self)
  exact valid_psiH.cut (d.sound _ _ (fun _ h => h.elim)
    (fun e (he : e = .gprf inst) => he ▸ inst_holds) (fun _ _ => trivial))

/-- The finite game bound for the same observation, for every recovery machine. -/
theorem hash_le (η : ℕ) (g : AdvMachine pmodel [msg] msg) :
    deduceAdv g.eval (Vec.rv pmodel (AdvClass.all _) (P.closeVec uw) Env.empty)
        ((P.hashTerm (P.close (nmO Name.r))).denote
          (fullInterp pmodel (AdvClass.all _)) Env.empty) η ≤
      (Nat.card (pmodel.Coin η msg) : ENNReal)⁻¹ := by
  have hε : ∀ y, Pr{let r ← $ᵗ (pmodel.Coin η msg)}[pmodel.sample η msg r = y] ≤
      (Nat.card (pmodel.Coin η msg) : ENNReal)⁻¹ := by
    intro y
    refine le_of_eq ((prEvent_congr _ _ (fun r => r = (msgEquiv η).symm y)
      (fun r => ((msgEquiv η).eq_symm_apply).symm)).trans ?_)
    exact SampleableType.prEvent_uniformSample_eq_singleton_natCard _
  have hz : inst.bad (AdvClass.all pmodel) Env.empty η = 0 := by
    refine prEvent_eq_zero_of_forall_not _ _ fun ρ hρ => ?_
    rw [Bool.eq_false_iff] at hρ
    refine hρ ((P.psiMsg_eq_true_iff _ uw (nmO Name.r) Env.empty ρ).2 fun t ht => ?_)
    rcases List.mem_append.1 ht with h | h <;> exact absurd h List.not_mem_nil
  have h := inst.hashRecovery_le (AdvClass.all pmodel) Env.empty η inst_syntactic trivial
    pmodel_uniformSampler hε g
  rw [hz, zero_add] at h
  unfold inst at h
  rw [pmodel_prfAdv, pmodel_prfAdv, zero_add, add_zero] at h
  exact h

end PRFExamples

namespace ChainModel

open Chain

/-- Three possible queries need two bits and give a multiplier of four. -/
@[expose] noncomputable def three : Schedule := ⟨fun _ => 0, fun _ => Polynomial.C 3⟩

/-- A single update has one candidate and no nested hash. -/
theorem one_update (η : ℕ) (ε : ENNReal) (g : Attack cmodel) :
    three.budget η cmodel_uniformSampler ε [.A] g = ε + 4 * ε := by
  have hc : P.calls (msgA []) = [] := rfl
  rw [Schedule.budget, PFunctor.WeightedPullback.bound, Schedule.update]
  simp only [hc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    cmodel_prfAdv, zero_add, add_zero, Finsupp.linearCombination_single, smul_eq_mul,
    Schedule.budget, three, Polynomial.eval_C, show Nat.clog 2 3 = 2 by decide]
  norm_num

/-- The index bits fit at parameter one and above for a machine that returns a constant. -/
theorem fits_constant (η : ℕ) (hη : 1 ≤ η) :
    three.Fits (AdvClass.all cmodel) Env.empty η [.A] (fun n => pure (zeros n)) := by
  rw [Schedule.Fits]
  refine ⟨fun _ => allQueriesSatisfy_pure _ _, fun _ => isQueryBoundP_pure _ _ _,
    fun _ _ _ _ _ => rfl, ?_, trivial⟩
  change (0 : Polynomial ℕ).eval η + Nat.clog 2 ((Polynomial.C 3).eval η) ≤ 2 ^ η
  rw [Polynomial.eval_zero, Polynomial.eval_C, zero_add, show Nat.clog 2 3 = 2 by decide]
  exact Nat.le_self_pow (by omega) _

/-- The complete finite bound in the table model for one update. Each of the four
charged guesses and the one candidate costs one message point mass. -/
theorem one_update_le (η : ℕ) (g : Attack cmodel)
    (hfit : three.Fits (AdvClass.all cmodel) Env.empty η [.A] g) :
    deduceAdv g.eval (Vec.rv cmodel (AdvClass.all _) leak Env.empty)
      ((P.close (ck [.A])).denote (fullInterp cmodel (AdvClass.all _)) Env.empty) η ≤
      (Nat.card (cmodel.Coin η msg) : ENNReal)⁻¹ +
        4 * (Nat.card (cmodel.Coin η msg) : ENNReal)⁻¹ := by
  rw [← one_update η _ g]
  refine three.secrecy_le _ _ η cmodel_uniformSampler cmodel_fstPair ?_ _ _ hfit
  intro y
  refine le_of_eq ((prEvent_congr _ _ (fun r => r = (PRFExamples.msgEquiv η).symm y)
    (fun r => ((PRFExamples.msgEquiv η).eq_symm_apply).symm)).trans ?_)
  exact SampleableType.prEvent_uniformSample_eq_singleton_natCard _

/-- At parameter zero the schedule has too few spare bits, even for the constant machine. -/
theorem no_room :
    ¬ three.Fits (AdvClass.all cmodel) Env.empty 0 [.A] (fun n => pure (zeros n)) := by
  rw [Schedule.Fits]
  intro h
  have ht := h.2.2.2.1
  change (0 : Polynomial ℕ).eval 0 + Nat.clog 2 ((Polynomial.C 3).eval 0) ≤ 2 ^ 0 at ht
  simp only [Polynomial.eval_zero, Polynomial.eval_C, show Nat.clog 2 3 = 2 by decide] at ht
  omega

/-- Expanding the source frame repeats the first call under the second input. -/
theorem two_query_occurrences : (P.calls (frame [.ROM, .ROM])).length = 3 := rfl

/-- The incremental two-query program pays at most twice even though the source term
mentions the first frame again in the second input. -/
theorem two_queries {η : ℕ} (ρ : cmodel.Tape η) :
    Cost.charge 0 1 (Cost.compile ρ [.ROM, .ROM]) ≤ 2 := by
  simpa using Cost.queries_le ρ [.ROM, .ROM]

end ChainModel

end Interop.Squirrel
