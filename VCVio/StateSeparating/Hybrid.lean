/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.StateSeparating.DistEquiv
public import PolyFun.PFunctor.Handler.Stateful.TestPullback

/-!
# State-separating handlers: hybrid arguments

Hybrid and linked-game advantage lemmas for `QueryImpl.Stateful` handlers with
explicit initial states.
-/

@[expose] public section

universe uₑ uₘ

open OracleSpec OracleComp

namespace QueryImpl.Stateful

variable {ιₑ : Type uₑ} {E : OracleSpec.{uₑ, 0} ιₑ}

/-- Hybrid lemma for any sequence of stateful handlers and explicit initial
states. -/
theorem advantage_hybrid {σ : ℕ → Type}
    (h : (i : ℕ) → QueryImpl.Stateful unifSpec E (σ i))
    (s : (i : ℕ) → σ i)
    (A : OracleComp E Bool) (n : ℕ) :
    (h 0).advantage (s 0) (h n) (s n) A ≤
      ∑ i ∈ Finset.range n, (h i).advantage (s i) (h (i + 1)) (s (i + 1)) A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (advantage_triangle _ _ _ _ _ _ _).trans (by gcongr)

/-- In a hybrid with `n` hops, each adjacent pair faces the same client once. The hop
index keeps the scores of different games separate. -/
noncomputable def hybridPullback (E : OracleSpec.{uₑ, 0} ιₑ) (n : ℕ) :
    PFunctor.WeightedPullback ENNReal (ℕ × OracleComp E Bool) (OracleComp E Bool) where
  weights A := ∑ i ∈ Finset.range n, Finsupp.single (i, A) 1
  residual _ := 0

/-- The hybrid inequality as a finite weighted demand on the adjacent games. -/
theorem hybridPullback_sound {σ : ℕ → Type}
    (h : (i : ℕ) → QueryImpl.Stateful unifSpec E (σ i))
    (s : (i : ℕ) → σ i) (n : ℕ) :
    (hybridPullback E n).Sound
      (fun p => (h p.1).advantage (s p.1) (h (p.1 + 1)) (s (p.1 + 1)) p.2)
      ((h 0).advantage (s 0) (h n) (s n)) := by
  intro A
  simpa only [PFunctor.WeightedPullback.bound, hybridPullback, map_sum,
    Finsupp.linearCombination_single, one_smul, zero_add] using advantage_hybrid h s A n

variable {ιₘ : Type uₘ}
  {M : OracleSpec.{uₘ, 0} ιₘ} {σP σ₀ σ₁ : Type}

/-- A probability handler with an explicit initial state. Its state type may differ
between the two games being compared. -/
abbrev Game (E : OracleSpec.{uₑ, 0} ιₑ) :=
  (σ : Type) × QueryImpl.Stateful unifSpec E σ × σ

/-- The result computation of a Boolean client, with the private final state hidden. -/
def Game.observe (g : Game E) (A : OracleComp E Bool) : ProbComp Bool :=
  g.2.1.runProb g.2.2 A

/-- Link a fixed package into either game and shift the client through that package. -/
def linkTests (outer : QueryImpl.Stateful M E σP) (sP : σP) :
    PFunctor.TestPullback (Game M) (OracleComp M Bool) (Game E) (OracleComp E Bool) where
  map g := ⟨σP × g.1, outer.link g.2.1, sP, g.2.2⟩
  pull := outer.shiftLeft sP

/-- The client translation commutes with observation before taking probabilities. -/
theorem linkTests_preserves (outer : QueryImpl.Stateful M E σP) (sP : σP) :
    (outer.linkTests sP).Preserves Game.observe Game.observe :=
  fun g A => run_link_eq_run_shiftLeft outer g.2.1 sP g.2.2 A

/-- On small oracle interfaces, shifting the client is the generic stateful pullback. -/
theorem shiftLeft_eq_pull {ι : Type} {J : OracleSpec.{0, 0} ι}
    (outer : QueryImpl.Stateful J E σP) (sP : σP) (A : OracleComp E Bool) :
    outer.shiftLeft sP A =
      (PFunctor.Handler.Stateful.linkPullback (E := E.toPFunctor) (M := J.toPFunctor)
        (m := ProbComp) (T := Unit) (α := Bool) outer sP).pull A := rfl

/-- Advantage form of the linked-game reduction. The outer handler and its
initial state are absorbed into the shifted client. -/
theorem advantage_link_left_eq_advantage_shiftLeft
    (outer : QueryImpl.Stateful M E σP) (sP : σP)
    (inner₀ : QueryImpl.Stateful unifSpec M σ₀) (s₀ : σ₀)
    (inner₁ : QueryImpl.Stateful unifSpec M σ₁) (s₁ : σ₁)
    (A : OracleComp E Bool) :
    (outer.link inner₀).advantage (sP, s₀) (outer.link inner₁) (sP, s₁) A =
      inner₀.advantage s₀ inner₁ s₁ (outer.shiftLeft sP A) := by
  have h := linkTests_preserves outer sP
  have h₀ := h ⟨σ₀, inner₀, s₀⟩ A
  have h₁ := h ⟨σ₁, inner₁, s₁⟩ A
  simp only [Game.observe, linkTests] at h₀ h₁
  unfold advantage
  rw [h₀, h₁]

end QueryImpl.Stateful
