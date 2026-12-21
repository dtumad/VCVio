/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.Rewinding.Threshold
public import VCVio.CryptoFoundations.Rewinding.ThresholdBounds
public import PolyFun.PFunctor.Free.Measure.Finder
import Mathlib.Probability.UniformOn

/-!
# Challenge trees as selected trees

`Rewinding.challenges C` is the program that asks the challenge of each round in order and
returns the challenge vector. This module reads three notions of the threshold finder as folds
over that program.

* A structured `VecTree C k` whose leaves satisfy a predicate exists exactly when the program
  has a selected tree with `k i` challenges at round `i` whose leaves satisfy it
  (`exists_vecTree_iff_wpFold_toOpSpec`). The direction from a `VecTree` uses `1 ≤ k i`: with a
  round of no branches a `VecTree` has no leaves, and a selected tree still has a node at every
  earlier round.
* `acceptRate f` is the weight of `f` under uniform challenges (`acceptRate_eq_wpFold_challenges`).
* `thresholdError C k` is one minus the slack of the program
  (`thresholdError_eq_one_sub_slack`).

The finder inequality and the existence threshold of `PolyFun/PFunctor/Free/Measure/Selected.lean`
then read in these terms. `acceptRate_le_thresholdError_add` is the success bound of a finder with
error `thresholdError C k`, for the finder that runs once below every challenge. An acceptance
rate above the threshold error gives a structured accepting tree
(`exists_vecTree_of_thresholdError_lt_acceptRate`), with no finder program.

`findChallenges` uses the challenge pool to select children and returns a proof of acceptance
at each leaf. Under uniform draws, `findChallenges_bounds` bounds success and expected leaf
visits for positive thresholds. It does not identify the distribution of ordered children
returned by `thresholdFinder`.

The recursions of `Rewinding/ThresholdBounds.lean` are the steps of these folds at one request:
`acceptRate_cons` is the integration spec, `thresholdError_cons` is the slack, and
`affine_error_compose` is the step of `PFunctor.FreeM.finder_bound`.
-/

public section

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

namespace Rewinding

/-! ## The program that asks a sequence of requests -/

section AskFin

variable {P : PFunctor.{0, 0}}

/-- Ask the requests `a 0`, …, `a (n - 1)` in order and return the answers. -/
@[expose] def askFin : (n : ℕ) → (a : Fin n → P.A) → FreeM P ((i : Fin n) → P.B (a i))
  | 0, _ => pure fun i => i.elim0
  | n + 1, a => FreeM.liftBind (a 0) fun b =>
      Fin.cons (α := fun i => P.B (a i)) b <$> askFin n fun i => a i.succ

/-- The slack of a sequence of requests is the product of the factors. -/
theorem slack_askFin [∀ a, Nonempty (P.B a)] (obs : P.A → ℝ≥0∞) :
    ∀ (n : ℕ) (a : Fin n → P.A), slack obs (askFin n a) = ∏ i, (1 - obs (a i))
  | 0, a => by simp [askFin]
  | n + 1, a => by
    rw [askFin, slack_liftBind_of_forall_eq obs (a 0) fun b =>
      (slack_map obs _ _).trans (slack_askFin obs n fun i => a i.succ), Fin.prod_univ_succ]

/-- The weight of an acceptance function under uniform answers to a sequence of requests is its
acceptance rate. -/
theorem acceptRate_eq_wpFold_lintegral [∀ a, Fintype (P.B a)] [∀ a, MeasurableSpace (P.B a)]
    [∀ a, MeasurableSingletonClass (P.B a)] (ν : (a : P.A) → Measure (P.B a))
    (hν : ∀ a b, ν a {b} = (Fintype.card (P.B a) : ℝ≥0∞)⁻¹) :
    ∀ (n : ℕ) (a : Fin n → P.A) (f : ((i : Fin n) → P.B (a i)) → Bool),
      acceptRate f = (askFin n a).wpFold (OpSpec.lintegral ν) fun c => if f c then 1 else 0
  | 0, a, f => by
    rw [askFin, wpFold_pure, acceptRate_eq_sum, Fintype.sum_unique, Fintype.card_unique,
      Nat.cast_one, div_one]
    exact congrArg (fun c => if f c then (1 : ℝ≥0∞) else 0) (Subsingleton.elim _ _)
  | n + 1, a, f => by
    rw [acceptRate_cons, askFin, wpFold_liftBind, OpSpec.lintegral_apply, lintegral_fintype]
    simp only [wpFold_map, hν, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [acceptRate_eq_wpFold_lintegral ν hν n fun i => a i.succ]

/-- A selected tree with `k (a i)` answers at request `i` gives a structured tree of answer
vectors with the same leaves. -/
theorem exists_vecTree_of_wpFold_toOpSpec (k : P.A → ℕ) :
    ∀ (n : ℕ) (a : Fin n → P.A) (F : ((i : Fin n) → P.B (a i)) → Prop),
      (askFin n a).wpFold (Display.subsetsOfCard k).toOpSpec F →
      ∃ t : VecTree (fun i => P.B (a i)) (fun i => k (a i)),
        t.IsStructured (fun _ ch => Function.Injective ch) ∧ ∀ p, F (t.leaf p)
  | 0, a, F, h =>
    ⟨VecTree.empty _ _, fun _ r => r.elim0, fun p => by
      have hp : (VecTree.empty (fun i => P.B (a i)) fun i => k (a i)).leaf p =
          fun i => i.elim0 := funext fun i => i.elim0
      rw [hp]
      exact h⟩
  | n + 1, a, F, h => by
    rw [askFin, wpFold_liftBind, Display.toOpSpec_apply_iff,
      Display.containsMarked_subsetsOfCard_iff] at h
    obtain ⟨s, hs, hsub⟩ := h
    let e : Fin (k (a 0)) ≃ s := (Finset.equivFinOfCardEq hs).symm
    have hsub' : ∀ j, (askFin n fun i => a i.succ).wpFold (Display.subsetsOfCard k).toOpSpec
        fun q => F (Fin.cons (α := fun i => P.B (a i)) (e j).val q) :=
      fun j => Eq.mp (wpFold_map _ _ _ _) (hsub (e j).property)
    choose T hT using fun j =>
      exists_vecTree_of_wpFold_toOpSpec k n (fun i => a i.succ) _ (hsub' j)
    exact ⟨VecTree.cons (C := fun i => P.B (a i)) (k := fun i => k (a i))
        fun j => ((e j).val, T j),
      VecTree.cons_isStructured _ (fun j j' hj => e.injective (Subtype.ext hj))
        fun j => (hT j).1,
      fun p => (hT (p 0)).2 _⟩

/-- A structured tree of answer vectors with at least one branch at every request gives a
selected tree with the same leaves. -/
theorem wpFold_toOpSpec_of_vecTree (k : P.A → ℕ) :
    ∀ (n : ℕ) (a : Fin n → P.A), (∀ i, 1 ≤ k (a i)) →
      ∀ (F : ((i : Fin n) → P.B (a i)) → Prop)
        (t : VecTree (fun i => P.B (a i)) (fun i => k (a i))),
        t.IsStructured (fun _ ch => Function.Injective ch) → (∀ p, F (t.leaf p)) →
        (askFin n a).wpFold (Display.subsetsOfCard k).toOpSpec F
  | 0, a, _, F, t, _, hF => by
    have hp : t.leaf (fun i => i.elim0) = fun i => i.elim0 := funext fun i => i.elim0
    have h := hF fun i => i.elim0
    rwa [hp] at h
  | n + 1, a, hk, F, t, ht, hF => by
    classical
    rw [askFin, wpFold_liftBind, Display.toOpSpec_apply_iff,
      Display.containsMarked_subsetsOfCard_iff]
    let p₀ : (i : Fin (n + 1)) → Fin (k (a i)) := fun i => ⟨0, hk i⟩
    have hroot : Function.Injective (t.siblings p₀ 0) := ht p₀ 0
    refine ⟨Finset.univ.image (t.siblings p₀ 0), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hroot, Finset.card_univ, Fintype.card_fin]
    · intro b hb
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
      refine Eq.mpr (wpFold_map _ _ _ _) ?_
      -- The first coordinate of a leaf depends on the first branch only.
      have hzero : ∀ q : (i : Fin n) → Fin (k (a i.succ)),
          t.leaf (Fin.cons (α := fun i => Fin (k (a i))) j q) 0 = t.siblings p₀ 0 j :=
        fun q => t.causal _ _ 0 fun s hs => by
          obtain rfl : s = 0 := Fin.le_zero_iff.1 hs
          simp
      let t' : VecTree (fun i : Fin n => P.B (a i.succ)) (fun i => k (a i.succ)) :=
        { leaf := fun q i => t.leaf (Fin.cons (α := fun i => Fin (k (a i))) j q) i.succ
          causal := fun q q' i h => t.causal _ _ _ fun s hs => by
            cases s using Fin.cases with
            | zero => rfl
            | succ s => simpa using h s (Fin.succ_le_succ_iff.1 hs) }
      refine wpFold_toOpSpec_of_vecTree k n (fun i => a i.succ) (fun i => hk i.succ) _ t' ?_ ?_
      · intro q i
        have h : Function.Injective
            (t.siblings (Fin.cons (α := fun i => Fin (k (a i))) j q) i.succ) := ht _ i.succ
        have heq : t'.siblings q i =
            t.siblings (Fin.cons (α := fun i => Fin (k (a i))) j q) i.succ :=
          funext fun j' => by
            change t.leaf (Fin.cons (α := fun i => Fin (k (a i))) j (Function.update q i j'))
              i.succ = t.leaf (Function.update (Fin.cons (α := fun i => Fin (k (a i))) j q)
                i.succ j') i.succ
            rw [Fin.cons_update]
        change Function.Injective (t'.siblings q i)
        rw [heq]
        exact h
      · intro q
        have hleaf : t.leaf (Fin.cons (α := fun i => Fin (k (a i))) j q) =
            Fin.cons (α := fun i => P.B (a i)) (t.siblings p₀ 0 j) (t'.leaf q) := by
          funext i
          cases i using Fin.cases with
          | zero => simpa using hzero q
          | succ i => simp [t']
        have h := hF (Fin.cons (α := fun i => Fin (k (a i))) j q)
        rwa [hleaf] at h

/-- Scaling each answer measure by the threshold multiplies the mass by the product
of the thresholds along the fixed sequence of requests. -/
theorem wpFold_smul_askFin [∀ a, MeasurableSpace (P.B a)]
    (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)] (k : P.A → ℕ) :
    ∀ (n : ℕ) (a : Fin n → P.A),
      wpFold (OpSpec.lintegral fun i => (k i : ℝ≥0∞) • ν i) (askFin n a) (fun _ => 1) =
        ∏ i, (k (a i) : ℝ≥0∞)
  | 0, _ => by simp [askFin]
  | n + 1, a => by
    rw [askFin, wpFold_liftBind, OpSpec.lintegral_apply, Fin.prod_univ_succ]
    simp only [wpFold_map, wpFold_smul_askFin ν k n (fun i => a i.succ)]
    rw [lintegral_const, smul_apply, measure_univ, smul_eq_mul, mul_one, mul_comm]

end AskFin

/-! ## Challenge vectors -/

section Challenges

variable {n : ℕ}

/-- The interface with one request for each round, answered by a challenge of that round. -/
abbrev challengeInterface (C : Fin n → Type) : PFunctor.{0, 0} :=
  ⟨Fin n, C⟩

/-- The program that asks the challenge of each round in order and returns the challenge
vector. -/
@[expose] def challenges (C : Fin n → Type) :
    FreeM (challengeInterface C) ((i : Fin n) → C i) :=
  askFin (P := challengeInterface C) n fun i => i

/-- The obstruction of threshold `k` at round `i`: the fraction of the challenges that fewer than
`k i` of them cover. -/
noncomputable abbrev thresholdObstruction (C : Fin n → Type) [∀ i, Fintype (C i)]
    (k : Fin n → ℕ) (i : Fin n) : ℝ≥0∞ :=
  ((k i - 1 : ℕ) : ℝ≥0∞) / (Fintype.card (C i) : ℝ≥0∞)

/-- A structured tree of challenge vectors whose leaves satisfy a predicate exists exactly when
the challenge program has a selected tree, with `k i` challenges at round `i`, whose leaves
satisfy it. -/
theorem exists_vecTree_iff_wpFold_toOpSpec (C : Fin n → Type) (k : Fin n → ℕ)
    (hk : ∀ i, 1 ≤ k i) (F : ((i : Fin n) → C i) → Prop) :
    (∃ t : VecTree C k, t.IsStructured (fun _ ch => Function.Injective ch) ∧
        ∀ p, F (t.leaf p)) ↔
      (challenges C).wpFold (Display.subsetsOfCard (P := challengeInterface C) k).toOpSpec F :=
  ⟨fun ⟨t, ht, hF⟩ =>
      wpFold_toOpSpec_of_vecTree (P := challengeInterface C) k n (fun i => i) hk F t ht hF,
    exists_vecTree_of_wpFold_toOpSpec (P := challengeInterface C) k n (fun i => i) F⟩

/-- The threshold error is one minus the slack of the challenge program. -/
theorem thresholdError_eq_one_sub_slack (C : Fin n → Type) [∀ i, Fintype (C i)]
    [∀ i, Nonempty (C i)] (k : Fin n → ℕ) :
    thresholdError C k =
      1 - slack (P := challengeInterface C) (thresholdObstruction C k) (challenges C) := by
  rw [challenges, slack_askFin (P := challengeInterface C)]
  rfl

/-- Pick successful children in the order of the finite sampler's challenge pool. -/
@[expose] def challengeSelector (C : Fin n → Type) [∀ i, SampleableType (C i)]
    [∀ i, DecidableEq (C i)] (k : Fin n → ℕ) :
    (Display.subsetsOfCard (P := challengeInterface C) k).Selector :=
  Display.Selector.subsetsOfCard (P := challengeInterface C) k (fun i => challengePool (C i))
    (fun i => nodup_challengePool (C i)) (fun _ b => mem_challengePool b)

/-- Search for a selected tree carrying a proof of acceptance at every leaf. The program
leaves the challenge requests and draws without replacement to the handler. -/
@[expose] def findChallenges (C : Fin n → Type) [∀ i, Fintype (C i)]
    [∀ i, SampleableType (C i)] [∀ i, DecidableEq (C i)]
    (k : Fin n → ℕ) (f : ((i : Fin n) → C i) → Bool) :
    FreeM (challengeInterface C).withDraw
      (Option (Display.Selected (Display.subsetsOfCard k)
        (fun x => PLift (f x = true)) (challenges C)) × ℕ) :=
  FreeM.findWith (P := challengeInterface C) (F := fun x => PLift (f x = true))
    _ (challengeSelector C k) (fun x => if h : f x then some ⟨h⟩ else none) (challenges C)

section Uniform

variable (C : Fin n → Type) [∀ i, Fintype (C i)] [∀ i, MeasurableSpace (C i)]
  [∀ i, MeasurableSingletonClass (C i)] (ν : (i : Fin n) → Measure (C i))
  (hν : ∀ i c, ν i {c} = (Fintype.card (C i) : ℝ≥0∞)⁻¹)

include hν

/-- The acceptance rate is the weight of the acceptance function under uniform challenges. -/
theorem acceptRate_eq_wpFold_challenges (f : ((i : Fin n) → C i) → Bool) :
    acceptRate f = (challenges C).wpFold (OpSpec.lintegral (P := challengeInterface C) ν)
      fun c => if f c then 1 else 0 :=
  acceptRate_eq_wpFold_lintegral (P := challengeInterface C) ν hν n (fun i => i) f

/-- The success bound of a finder with error `thresholdError C k`, for the finder that runs once
below every challenge: the acceptance rate is at most the threshold error plus its complement
times the probability that the finder returns `k i` accepting challenges at every round. -/
theorem acceptRate_le_thresholdError_add [∀ i, DecidableEq (C i)]
    [∀ i, IsProbabilityMeasure (ν i)] (k : Fin n → ℕ) (f : ((i : Fin n) → C i) → Bool) :
    acceptRate f ≤ thresholdError C k + (1 - thresholdError C k) *
      (challenges C).wpFold
        (OpSpec.finder (P := challengeInterface C) (Display.subsetsOfCard k) ν)
        fun c => if f c then 1 else 0 := by
  have : ∀ i, Nonempty (C i) := fun i => (ν i).nonempty_of_neZero
  have hbound := finder_bound (P := challengeInterface C) (Display.subsetsOfCard k) ν
    (obs := thresholdObstruction C k)
    (fun i G hG => (measure_le_of_not_containsMarked_subsetsOfCard
      (P := challengeInterface C) ν k i (fun c => (hν i c).le) G hG).trans_eq
        (div_eq_mul_inv _ _).symm)
    (f := fun c => if f c then 1 else 0) (fun c => by split <;> simp) (challenges C)
  have hslack : slack (P := challengeInterface C) (thresholdObstruction C k) (challenges C) =
      1 - thresholdError C k := by
    rw [thresholdError_eq_one_sub_slack,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (slack_le_one _ _)]
  rw [acceptRate_eq_wpFold_challenges C ν hν, ← hslack, thresholdError_eq_one_sub_slack]
  exact hbound

/-- The success and leaf-count bounds hold for any choice of supported children and any
leaf certificate whose presence agrees with the acceptance test. -/
theorem findWith_challenges_bounds [∀ i, DecidableEq (C i)] [∀ i, IsProbabilityMeasure (ν i)]
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i) (f : ((i : Fin n) → C i) → Bool)
    (sel : (Display.subsetsOfCard (P := challengeInterface C) k).Selector)
    {F : ((i : Fin n) → C i) → Type} (leaf : (x : _) → Option (F x))
    (hf : ∀ x, (leaf x).isSome = f x) :
    let run := FreeM.findWith (P := challengeInterface C) _ sel leaf (challenges C)
    let Φ := OpSpec.finderRun (P := challengeInterface C) ν
    (acceptRate f ≤ thresholdError C k + (1 - thresholdError C k) *
      run.wpFold Φ (fun z => if z.1.isSome then 1 else 0)) ∧
    run.wpFold Φ (fun z => (z.2 : ℝ≥0∞)) ≤ ∏ i, (k i : ℝ≥0∞) := by
  intro run Φ
  constructor
  · dsimp only [run, Φ]
    rw [wpFold_findWith_success]
    simpa only [hf] using acceptRate_le_thresholdError_add C ν hν k f
  · exact (wpFold_findWith_count_le (P := challengeInterface C) ν k sel hk hν
      leaf (challenges C)).trans_eq (wpFold_smul_askFin (P := challengeInterface C) ν k n
        (fun i => i))

/-- The bounds for the selected-tree search using the challenge sampler's enumeration. -/
theorem findChallenges_bounds [∀ i, SampleableType (C i)] [∀ i, DecidableEq (C i)]
    [∀ i, IsProbabilityMeasure (ν i)] (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i)
    (f : ((i : Fin n) → C i) → Bool) :
    let run := findChallenges C k f
    let Φ := OpSpec.finderRun (P := challengeInterface C) ν
    (acceptRate f ≤ thresholdError C k + (1 - thresholdError C k) *
      run.wpFold Φ (fun z => if z.1.isSome then 1 else 0)) ∧
    run.wpFold Φ (fun z => (z.2 : ℝ≥0∞)) ≤ ∏ i, (k i : ℝ≥0∞) :=
  findWith_challenges_bounds C ν hν k hk f (challengeSelector C k)
    (F := fun x => PLift (f x = true)) (fun x => if h : f x then some ⟨h⟩ else none)
    (by intro x; split <;> simp_all)

/-- Success and expected leaf count of PolyFun's selected-tree finder on a fixed sequence
of uniform challenges. The leaf test accepts exactly the vectors on which `f` returns true. -/
theorem find_challenges_bounds [∀ i, DecidableEq (C i)] [∀ i, IsProbabilityMeasure (ν i)]
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i) (f : ((i : Fin n) → C i) → Bool) :
    let leaf := fun x => if f x then some () else none
    let run := FreeM.find (P := challengeInterface C) (F := fun _ => Unit)
      (Display.subsetsOfCard k) leaf (challenges C)
    let Φ := OpSpec.finderRun (P := challengeInterface C) ν
    (acceptRate f ≤ thresholdError C k + (1 - thresholdError C k) *
      run.wpFold Φ (fun z => if z.1.isSome then 1 else 0)) ∧
    run.wpFold Φ (fun z => (z.2 : ℝ≥0∞)) ≤ ∏ i, (k i : ℝ≥0∞) :=
  findWith_challenges_bounds C ν hν k hk f (.classical _) (F := fun _ => Unit)
    (fun x => if f x then some () else none) (by intro x; cases f x <;> rfl)

end Uniform

/-- **The existence threshold for challenge trees.** An acceptance function whose acceptance
rate is above the threshold error has a structured tree of accepting challenge vectors. -/
theorem exists_vecTree_of_thresholdError_lt_acceptRate (C : Fin n → Type) [∀ i, Fintype (C i)]
    (k : Fin n → ℕ) (f : ((i : Fin n) → C i) → Bool)
    (h : thresholdError C k < acceptRate f) :
    ∃ t : VecTree C k, t.IsStructured (fun _ ch => Function.Injective ch) ∧
      ∀ p, f (t.leaf p) = true := by
  classical
  -- With an empty round there is no challenge vector and the acceptance rate is zero.
  have hne : ∀ i, Nonempty (C i) := by
    by_contra hcon
    obtain ⟨i, hi⟩ := not_forall.1 hcon
    have : IsEmpty ((i : Fin n) → C i) := ⟨fun c => hi ⟨c i⟩⟩
    have h0 : acceptRate f = 0 := by
      rw [acceptRate_eq_sum]
      simp
    rw [h0] at h
    exact not_lt_bot h
  let _ : ∀ i, MeasurableSpace (C i) := fun _ => ⊤
  have : ∀ i, MeasurableSingletonClass (C i) := fun _ => ⟨fun _ => trivial⟩
  let ν : (i : Fin n) → Measure (C i) := fun _ => ProbabilityTheory.uniformOn Set.univ
  have hν : ∀ i c, ν i {c} = (Fintype.card (C i) : ℝ≥0∞)⁻¹ := fun i c => by
    simp [ν, ProbabilityTheory.uniformOn_univ]
  have : ∀ i, IsProbabilityMeasure (ν i) := fun _ =>
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hlt : 1 - slack (P := challengeInterface C) (thresholdObstruction C k) (challenges C) <
      (challenges C).wpFold (OpSpec.lintegral (P := challengeInterface C) ν)
        fun c => if f c = true then 1 else 0 := by
    rw [← thresholdError_eq_one_sub_slack]
    exact h.trans_eq (acceptRate_eq_wpFold_challenges C ν hν f)
  exact exists_vecTree_of_wpFold_toOpSpec (P := challengeInterface C) k n (fun i => i) _
    (wpFold_toOpSpec_of_one_sub_slack_lt (P := challengeInterface C) (Display.subsetsOfCard k) ν
      (fun i G hG => (measure_le_of_not_containsMarked_subsetsOfCard
        (P := challengeInterface C) ν k i (fun c => (hν i c).le) G hG).trans_eq
          (div_eq_mul_inv _ _).symm)
      (fun c => f c = true) (challenges C) hlt)

end Challenges

end Rewinding
