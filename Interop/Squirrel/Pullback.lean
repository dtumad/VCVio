/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Interop.Squirrel.Derivation

/-!
# Weighted tests for Squirrel game changes

G.PRF uses two PRF adversaries and charges a failed message condition once. The equality
test for recovery then adds a fresh-name guessing bound. Rw-Oracle keeps the original
attacker and charges its guessing reduction by the size of the sampled index space.
All bounds hold at one security parameter and name the machines that incur each term.
-/

public section

namespace Interop.Squirrel

open IPFunctor IPFunctor.ScopedSignature OracleComp OracleSpec PRFScheme
open PFunctor (WeightedPullback)

variable {B : Type} {D : Decl B} {M : Model D}

namespace PRFInstance

variable (e : PRFInstance D) (C : AdvClass M) (env : Env (Kind.Value M) []) (η : ℕ)

/-- The probability that the message has already been hashed in the simulated context. -/
@[expose] noncomputable def bad : ENNReal :=
  Pr{let ρ ← $ᵗ (M.Tape η)}[(e.P.psiMsg e.u e.m).denote (fullInterp M C) env η ρ = false]

/-- The two real experiments of G.PRF use one copy of each named PRF adversary. -/
@[expose] noncomputable def games :
    WeightedPullback ENNReal (PRFAdversary (e.P.Dom M η) (e.P.Rng M η))
      (Machine M (e.τs ++ [e.P.hTy]) .bool) :=
  .pair (e.P.hashReduction η e.u e.m) (e.P.freshReduction η e.u e.m) (fun _ => e.bad C env η)

/-- The game inequality includes the failure probability without a negligibility assumption. -/
theorem games_sound (hs : e.Syntactic) (hU : M.UniformSampler e.P.hTy) :
    (e.games C env η).Sound (e.P.prfAdv M η hU) (fun A =>
      advantage A.test (Vec.rv M C e.lhs env) (Vec.rv M C e.rhs env) η) := by
  obtain ⟨hg, hmg, hku, hkm, hpu, hpm, hfu, hfm, hnk, hnu, hnm⟩ := hs
  intro A
  rw [games, WeightedPullback.bound_pair, add_comm]
  exact e.P.advantage_le e.u e.m A hU e.nn e.i hnk hg hmg hku hkm hpu hpm hfu hfm hnu hnm C env

/-- The recovery test checks equality with the challenge. Its residual bounds recovery
in the fresh world. -/
@[expose] noncomputable def recovery (hh : e.P.hTy.IsGround) (ε : ENNReal) :
    WeightedPullback ENNReal (Machine M (e.τs ++ [e.P.hTy]) .bool)
      (AdvMachine M e.τs e.P.hTy) :=
  ⟨fun g => Finsupp.single (Machine.deduce hh g) 1, fun _ => ε⟩

/-- FreshR and Rw-Equiv bound recovery by the equality test and a point mass. -/
theorem recovery_sound (hs : e.Syntactic) (hh : e.P.hTy.IsGround) {ε : ENNReal}
    (hε : ∀ y, Pr{let r ← $ᵗ (M.Coin η e.P.hTy)}[M.sample η e.P.hTy r = y] ≤ ε) :
    (e.recovery (M := M) hh ε).Sound
      (fun A => advantage A.test (Vec.rv M C e.lhs env) (Vec.rv M C e.rhs env) η)
      (fun g => deduceAdv g.eval (Vec.rv M C (e.P.closeVec e.u) env)
        ((e.P.hashTerm (e.P.close e.m)).denote (fullInterp M C) env) η) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hnu, _⟩ := hs
  intro g
  have hu := hnu.freshAt (k := M.nameSlot e.nn e.i) (fun _ => rfl) C env
  have hf := deduceAdv_nameAt_le e.nn e.i g.eval hu η hε
  simp only [WeightedPullback.bound, recovery, Finsupp.linearCombination_single, one_smul,
    lhs, rhs, Vec.rv_snoc]
  exact (deduceAdv_le_add_advantage hh g _ _ _ (M.nameAt e.nn e.i) η).trans
    (add_le_add_left hf _)

/-- Recovering the keyed hash costs the fresh point mass, the failed message condition and
the two PRF advantages of the same equality test. -/
theorem hashRecovery_le (hs : e.Syntactic) (hh : e.P.hTy.IsGround)
    (hU : M.UniformSampler e.P.hTy) {ε : ENNReal}
    (hε : ∀ y, Pr{let r ← $ᵗ (M.Coin η e.P.hTy)}[M.sample η e.P.hTy r = y] ≤ ε)
    (g : AdvMachine M e.τs e.P.hTy) :
    deduceAdv g.eval (Vec.rv M C (e.P.closeVec e.u) env)
        ((e.P.hashTerm (e.P.close e.m)).denote (fullInterp M C) env) η ≤
      ε + (e.bad C env η +
        (e.P.prfAdv M η hU (e.P.hashReduction η e.u e.m (Machine.deduce hh g)) +
          e.P.prfAdv M η hU (e.P.freshReduction η e.u e.m (Machine.deduce hh g)))) := by
  have h := (e.recovery_sound C env η hs hh hε).comp (e.games_sound C env η hs hU) g
  rw [WeightedPullback.bound_comp] at h
  simpa only [recovery, games, WeightedPullback.bound, WeightedPullback.pair, map_add,
    Finsupp.linearCombination_single, one_smul] using h

/-- The same secrecy claim in the logic. The PRF premise here concerns the same vector,
message and fresh name as the concrete bound in `hashRecovery_le`. -/
@[expose] def hashSecrecy {enc : EncInstance D → Prop} {prf : PRFRule D → Prop}
    {R : Model D → Prop} {Θ : List (Form D [])} (hs : e.Syntactic) (hh : e.P.hTy.IsGround)
    (ho : Ty.SecrecyOrder e.τs e.P.hTy) (hl : Ty.HasLabel D.labels .large e.P.hTy)
    (hp : prf (.gprf e)) (hmsg : Derivation D enc prf R Θ (.box (e.P.psiMsg e.u e.m))) :
    Derivation D enc prf R Θ
      (.nonDed (e.P.closeVec e.u) (e.P.hashTerm (e.P.close e.m)) ho) :=
  .nonDedRwEquiv hh
    (.nonDedFreshR _ e.nn e.i ho hl hs.2.2.2.2.2.2.2.2.2.1)
    (.equivPRF e hp hs hmsg)

end PRFInstance

section Oracle

variable {τs : List (Ty B)} {a b β : Ty B} (ha : a.IsGround) (hβ : β.IsGround)
  (p q : Polynomial ℕ) (η : ℕ)

/-- The two tests of Rw-Oracle are success under the changed oracle and disagreement
at the query selected by `rwGuess`. Only the latter incurs the guessing factor. -/
@[expose] noncomputable def oraclePullback :
    WeightedPullback ENNReal
      (AdvMachine M (τs ++ [.arrow a b]) β ⊕ AdvMachine M (τs ++ [.arrow a b]) a)
      (AdvMachine M (τs ++ [.arrow a b]) β) where
  weights g := Finsupp.single (.inl g) 1 +
    Finsupp.single (.inr (g.rwGuess p q ha hβ)) (2 ^ Nat.clog 2 (q.eval η))
  residual _ := 0

/-- A concrete Rw-Oracle bound with the reads, queries and unused tape checked for this
machine at this parameter. -/
theorem oraclePullback_le (g : AdvMachine M (τs ++ [.arrow a b]) β)
    (u : VecRV M τs) (v : RV M β) (o o' : RV M (.arrow a b))
    (hg : Machine.ReadsBelow g fun n => p.eval n) (hq : Machine.QueryBound g fun n => q.eval n)
    (hu : u.ReadsBelow fun n => p.eval n) (ho : o.ReadsBelow fun n => p.eval n)
    (ho' : o'.ReadsBelow fun n => p.eval n)
    (hη : p.eval η + Nat.clog 2 (q.eval η) ≤ M.lenA η) :
    deduceAdv g.eval (VecRV.snoc u o) v η ≤
      (oraclePullback ha hβ p q η).bound (Sum.elim
        (fun f => deduceAdv f.eval (VecRV.snoc u o') v η)
        (fun k => Pr{let ρ ← $ᵗ (M.Tape η)}[
          o η ρ (Ty.appVals (k.eval η ρ.1) (VecRV.snoc u o η ρ)) ≠
            o' η ρ (Ty.appVals (k.eval η ρ.1) (VecRV.snoc u o η ρ))])) g := by
  simp only [WeightedPullback.bound, oraclePullback, map_add,
    Finsupp.linearCombination_single, one_mul, smul_eq_mul, zero_add, Sum.elim_inl, Sum.elim_inr]
  exact (deduceAdv_le_add_faulty ha hβ g u v o o' η).1.trans
    (add_le_add_right (prEvent_faultyAt_le ha hβ g u hg hq o o' hu ho ho' hη) _)

end Oracle

end Interop.Squirrel
