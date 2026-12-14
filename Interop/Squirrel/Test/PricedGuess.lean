/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Interop.Squirrel.PricedGuess
public import Interop.Squirrel.Test.ChainModel
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Measure

/-!
# Security loss and execution cost of guessing

The attacker pays seven ticks and makes three adaptive queries. The guessing index has
four possibilities. The fourth uses the fallback sampler.
-/

public section

namespace Interop.Squirrel.PricedGuess.Checks

open IPFunctor.ScopedSignature IPFunctor.CostD OracleComp ChainModel
open PFunctor.FreeM

noncomputable section

abbrev inputs : List (Ty Chain.Base) := [.arrow .bool .bool]

def bit (η : ℕ) (v : Bool) : cmodel.InQuery η inputs :=
  ⟨.arrow .bool .bool, .zero, Env.cons v Env.empty⟩

/-- The next input is the previous reply. -/
def attacker : AdvMachine cmodel inputs .bool := fun η => do
  let x ← Machine.ask (bit η false)
  let y ← Machine.ask (bit η x)
  Machine.ask (bit η y)

def client (η : ℕ) : Code (cmodel.Iface η inputs) Bool := do
  let _ ← tick 7
  let x ← call (P := (cmodel.Iface η inputs).toPFunctor) (Sum.inr (bit η false))
  let y ← call (P := (cmodel.Iface η inputs).toPFunctor) (Sum.inr (bit η x))
  call (P := (cmodel.Iface η inputs).toPFunctor) (Sum.inr (bit η y))

theorem budget (η : ℕ) (w : ℕ → ℕ) :
    (client η).IsChargeBound (Sum.elim (fun _ => 1) w) (w 7 + 3) := by
  refine ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => ?_⟩⟩⟩⟩
  case refine_5 =>
    change 0 + w 7 + 1 + 1 + 1 ≤ w 7 + 3
    omega
  all_goals simp [Sum.elim]

def priced (η : ℕ) : Priced (attacker η) 10 3 :=
  ⟨client η, rfl, budget η id, budget η (fun _ => 0)⟩

theorem no_reads : Machine.ReadsBelow attacker (fun n => (0 : Polynomial ℕ).eval n) :=
  fun _ => allQueriesSatisfy_bind (Machine.allQueriesSatisfy_ask _ _) fun _ =>
    allQueriesSatisfy_bind (Machine.allQueriesSatisfy_ask _ _) fun _ =>
      Machine.allQueriesSatisfy_ask _ _

theorem three : Machine.QueryBound attacker (fun n => (Polynomial.C 3).eval n) := by
  intro η
  simp only [Polynomial.eval_C]
  refine isQueryBoundP_bind_le (m := 2) (Machine.isQueryBoundP_ask _) (fun _ _ => ?_) le_rfl
  exact isQueryBoundP_bind_le (Machine.isQueryBoundP_ask _)
    (fun _ _ => Machine.isQueryBoundP_ask _) le_rfl

def prices : Price := ⟨2, 3, 4⟩

def guessed : AdvMachine cmodel inputs .bool :=
  AdvMachine.rwGuess (τs := []) (a := .bool) (b := .bool) (β := .bool)
    0 (Polynomial.C 3) trivial trivial attacker

/-- One priced execution with two index bits, three intercepted calls and one fallback bit. -/
def singleRun : Implementation (guessed 1) 28 := by
  have h := implement (Γ := []) (g := attacker) prices trivial trivial 0
    (Polynomial.C 3) (priced 1)
  simpa only [Polynomial.eval_C, show Nat.clog 2 3 = 2 by decide] using! h

def world (f : Bool → Bool) : RV cmodel (.arrow .bool .bool) := fun _ _ => f

def empty : VecRV cmodel [] := fun _ _ => Env.empty

def goal : RV cmodel .bool := fun _ _ => true

/-- The fourfold loss appears on the disagreement event only. -/
theorem four :
    deduceAdv attacker.eval (VecRV.snoc empty (world (fun _ => true))) goal 1 ≤
      deduceAdv attacker.eval (VecRV.snoc empty (world id)) goal 1 +
      4 * disagreement empty (world (fun _ => true)) (world id) 1 guessed := by
  have h := certify (Γ := []) (a := .bool) (b := .bool) (β := .bool) (g := attacker)
    trivial trivial prices 0 (Polynomial.C 3)
    empty goal (world (fun _ => true)) (world id) (priced 1) no_reads three (fun _ i => nomatch i)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (by rw [Polynomial.eval_C, Polynomial.eval_zero]; exact le_refl 2)
  simpa only [PFunctor.WeightedPullback.bound, oraclePullback, map_add,
    Finsupp.linearCombination_single, one_mul, smul_eq_mul, Sum.elim_inl, Sum.elim_inr,
    zero_add, Polynomial.eval_C, show Nat.clog 2 3 = 2 by decide,
    show (2 : ENNReal) ^ 2 = 4 by norm_num] using! h.bound

private def bits (x y : Bool) : cmodel.TapeA 1 :=
  fun i => if i.val = 0 then x else y

private theorem guessed_false (ρ : cmodel.Tape 1) :
    Ty.appVals (guessed.eval 1 ρ.1) (VecRV.snoc empty (world (fun _ => true)) 1 ρ) ≠ true ↔
      ρ.1 = bits false false := by
  have h : ρ.1 = bits (ρ.1 ⟨0, by decide⟩) (ρ.1 ⟨1, by decide⟩) := by
    funext i
    change Fin 2 at i
    fin_cases i <;> rfl
  rw [h]
  unfold guessed AdvMachine.rwGuess
  rw [show (fun n => Nat.clog 2 ((Polynomial.C 3 : Polynomial ℕ).eval n)) =
    (fun _ => 2) by funext n; rw [Polynomial.eval_C]; decide,
    show (fun n => (0 : Polynomial ℕ).eval n) = (fun _ => 0) by simp]
  rw [AdvMachine.appVals_eval, Ty.curry_eq_ofRes (τ := .bool) trivial,
    Machine.run_rename]
  erw [Machine.run_guess]
  have he : AdvMachine.withOracleFirst (τs := []) (a := .bool) (b := .bool) (β := .bool)
      trivial attacker 1 = attacker 1 := rfl
  erw [he]
  unfold attacker Machine.ask
  erw [runLog_query_bind, runLog_query_bind, runLog_query]
  cases ρ.1 ⟨0, by decide⟩ <;> cases ρ.1 ⟨1, by decide⟩
  · exact ⟨fun _ => rfl, fun _ => Bool.false_ne_true⟩
  · exact iff_of_false (fun hn => hn rfl)
      (fun he => (by decide : true ≠ false) (congrFun he ⟨1, by decide⟩))
  · exact iff_of_false (fun hn => hn rfl)
      (fun he => (by decide : true ≠ false) (congrFun he ⟨0, by decide⟩))
  · exact iff_of_false (fun hn => hn rfl)
      (fun he => (by decide : true ≠ false) (congrFun he ⟨0, by decide⟩))

/-- The security multiplier is tight. The original attacker always succeeds, its success
after replacement is zero, and exactly one of the four tapes witnesses disagreement. -/
theorem tight :
    deduceAdv attacker.eval (VecRV.snoc empty (world (fun _ => true))) goal 1 = 1 ∧
    deduceAdv attacker.eval (VecRV.snoc empty (world id)) goal 1 = 0 ∧
    disagreement empty (world (fun _ => true)) (world id) 1 guessed = (4 : ENNReal)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · exact (prEvent_congr _ _ (fun _ => True) (fun _ => iff_true_intro rfl)).trans
      (prEvent_true_eq_one _)
  · exact prEvent_eq_zero_of_forall_not _ _ (fun _ => Bool.false_ne_true)
  · unfold disagreement
    refine (prEvent_congr _ _ (fun ρ => ρ.1 = bits false false)
      (fun ρ => (ne_comm.trans (guessed_false ρ)))).trans ?_
    rw [SampleableType.prEvent_uniformSample_fst (fun t => t = bits false false),
      SampleableType.prEvent_uniformSample_eq_singleton_natCard]
    change ((Nat.card (Fin 2 → Bool) : ENNReal))⁻¹ = _
    norm_num [Nat.card_eq_fintype_card]

/-- Different prices remain attached to the two roles even with identical guessing code
after erasure. -/
example : Nonempty (Implementation (guessed 1) 28) ∧
    Nonempty (Implementation (guessed 1) 31) := by
  have h := twice (Γ := []) (a := .bool) (b := .bool) (β := .bool) (g := attacker)
    trivial trivial prices 0 (Polynomial.C 3)
    empty goal (world (fun _ => true)) (world id) (world Bool.not) ⟨2, 4, 4⟩ (priced 1)
    no_reads three
    (fun _ i => nomatch i) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (by rw [Polynomial.eval_C, Polynomial.eval_zero]; exact le_refl 2)
  constructor
  · have hw := h.covers (.inr guessed) (by
      classical
      simp [PFunctor.WeightedPullback.comp, oraclePullback, left, map_add,
        Finsupp.linearCombination_single, Finsupp.mem_support_iff,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single, guessed])
    simpa only [obligations, Sum.elim_inl, Sum.elim_inr, Polynomial.eval_C,
      show Nat.clog 2 3 = 2 by decide] using! hw
  · have hw := h.covers (.inl (.inr guessed)) (by
      classical
      simp [PFunctor.WeightedPullback.comp, oraclePullback, left, map_add,
        Finsupp.linearCombination_single, Finsupp.mem_support_iff,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single, guessed])
    simpa only [obligations, Sum.elim_inl, Sum.elim_inr, Polynomial.eval_C,
      show Nat.clog 2 3 = 2 by decide] using! hw

/-- The fourth index misses all three calls, and the second selects the first reply. -/
example (x y : Bool) :
    select (advance (advance (advance (.inl 3) (some false)) (some x)) (some y)) [] = none ∧
    select (advance (advance (advance (.inl 1) (some false)) (some x)) (some y)) [] =
      some x := ⟨rfl, rfl⟩

/-- With zero candidate queries the fallback is executed and no index bits are read. -/
example (d : Code (cmodel.Iface 1 inputs) Bool) :
    erase (guess prices 0 (Nat.clog 2 0) (fun _ => none) id
      (pure ()) d) = erase d := by
  rw [show Nat.clog 2 0 = 0 by decide]
  rfl

/-- Re-reading the same tape offset costs two requests even with a zero input-query bound. -/
example :
    let x : OracleComp (cmodel.Iface 1 inputs) Bool := Machine.read 0 >>= fun _ => Machine.read 0
    x.IsQueryBoundP (fun t => t.isRight = true) 0 ∧
      ¬ (embed x).IsChargeBound requests 1 := by
  intro x
  refine ⟨isQueryBoundP_bind_le (m := 0) (Machine.isQueryBoundP_read _ 0)
    (fun _ _ => Machine.isQueryBoundP_read _ 0) le_rfl, fun h => ?_⟩
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (h.2 false).1

/-- Erasing ticks preserves answers but loses evidence of the seven local steps. -/
example : erase (client 1) = erase (embed (attacker 1)) ∧
    (embed (attacker 1)).IsChargeBound time 3 ∧ ¬ (client 1).IsChargeBound time 9 := by
  refine ⟨(priced 1).correct.trans (erase_embed _).symm, embed_bound ?_, fun h => ?_⟩
  · exact ⟨by decide, fun _ => ⟨(by decide : (2 : ℕ) ≤ 3), fun _ => ⟨le_rfl, fun _ => le_rfl⟩⟩⟩
  · exact (by decide : ¬ (10 : ℕ) ≤ 9) (((h.2 PUnit.unit).2 false).2 false).1

end

end Interop.Squirrel.PricedGuess.Checks
