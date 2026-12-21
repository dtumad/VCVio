/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Positions
public import PolyFun.PFunctor.Free.WP.StatePullback
public import VCVio.ProgramLogic.Unary.HoareTriple
public import VCVio.EvalDist.MeasureTVDist.Event
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.EvalDist.MeasureTVDist.Bind
public import VCVio.OracleComp.EvalDist.Sum

/-!
# Identical until bad for `simulateQ`

This file proves the fundamental lemma of game playing for two stateful oracle handlers. A
predicate `bad` on the shared state type marks the bad states. Suppose the handlers `impl₁` and
`impl₂`

* give every event the same probability on steps that start and end in a good state, and
* keep bad states bad: every step from a bad state ends in a bad state.

Then the two runs of any computation from the same starting state give every event the same
probability jointly with a good final state. Their outputs are within total variation distance
`Pr[bad]`, the probability that the first run ends in a bad state.

The handlers must agree only on good-to-good steps. They may differ on the step that enters a
bad state, as when the step that sets a bad flag also answers differently. Agreement from every
good starting state, as equal one-step runs or as equal one-step distributions, is a special case.

The ε-perturbed version lets the handlers differ by total variation at most `ε` on each query in
a set `S` of charged queries from a good state, and asks them to agree on the other queries. A
computation that makes at most `qS` charged queries then has runs within `qS * ε + Pr[bad]`.

Total variation is `measureETVDist`, the total variation distance between the output measures,
with values in `ℝ≥0∞`. All declarations below are in the namespace
`OracleComp.ProgramLogic.Relational`.

## Main statements

* `prEvent_simulateQ_run_and_not_bad_eq`: the two runs give every event the same probability
  jointly with a good final state.
* `prEvent_simulateQ_run_bad_eq`: the two runs end in a bad state with the same probability.
* `measureETVDist_simulateQ_run'_le_prEvent_bad`: identical until bad. The outputs of the two
  runs are within the probability of ending in a bad state in total variation.
  `measureETVDist_simulateQ_run_le_prEvent_bad` states the same for output-state pairs.
* `measureETVDist_simulateQ_run'_le_prEvent_bad_of_run_eq`,
  `measureETVDist_simulateQ_run'_le_prEvent_bad_of_evalDistEq`: the same bound when the handlers
  agree from good states as computations or in distribution.
* `measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad`: the ε-perturbed version,
  with bound `qS * ε + Pr[bad]`.
* `measureETVDist_simulateQ_run_le_queryBoundP_mul`: with no bad states, the bound is `qS * ε`.
-/

public section

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal OracleSpec.PrimitiveQuery

universe u u'

namespace OracleComp.ProgramLogic.Relational

variable {ι : Type u} {spec : OracleSpec.{u, 0} ι} {ι' : Type u'} {spec' : OracleSpec.{u', 0} ι'}
  {α σ : Type}

/-- A simulation started from a bad state ends in a bad state whenever its handler keeps bad
states bad. -/
theorem forall_mem_support_simulateQ_run_of_bad
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl t).run s), bad z.2)
    (oa : OracleComp spec α) {s₀ : σ} (h_bad : bad s₀) :
    ∀ z ∈ support ((simulateQ impl oa).run s₀), bad z.2 := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h_bad
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨us, hus, hz⟩ := hz
    exact ih us.1 (h_mono t s₀ h_bad us hus) z hz

variable [AnswerMeasure spec']

/-- Two simulations whose handlers agree on good-to-good steps and keep bad states bad give every
event the same probability away from a bad final state. -/
theorem prEvent_simulateQ_run_and_not_bad_eq
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) (p : α × σ → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s₀}[p z ∧ ¬bad z.2] =
      Pr{let z ← (simulateQ impl₂ oa).run s₀}[p z ∧ ¬bad z.2] := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure a => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind t k ih =>
    by_cases hb : bad s₀
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h =>
          h.2 (forall_mem_support_simulateQ_run_of_bad impl₁ bad h_mono₁ _ hb z hz),
        prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h =>
          h.2 (forall_mem_support_simulateQ_run_of_bad impl₂ bad h_mono₂ _ hb z hz)]
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind]
      let : MeasurableSpace (spec.Range t × σ) := ⊤
      let G : Set (spec.Range t × σ) := {us | ¬bad us.2}
      have hcont (impl : QueryImpl spec (StateT σ (OracleComp spec')))
          (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl t).run s), bad z.2)
          (us : spec.Range t × σ) :
          Pr{let z ← (simulateQ impl (k us.1)).run us.2}[p z ∧ ¬bad z.2] =
            G.indicator (fun us =>
              Pr{let z ← (simulateQ impl (k us.1)).run us.2}[p z ∧ ¬bad z.2]) us := by
        by_cases hus : bad us.2
        · rw [Set.indicator_of_notMem (by simpa [G] using hus),
            prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h =>
              h.2 (forall_mem_support_simulateQ_run_of_bad impl bad h_mono _ hus z hz)]
        · rw [Set.indicator_of_mem (by simpa [G] using hus)]
      have hrestrict : 𝒟[(impl₁ t).run s₀].restrict G = 𝒟[(impl₂ t).run s₀].restrict G := by
        refine Measure.ext fun A hA => ?_
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
        change 𝒟[(impl₁ t).run s₀] {z | z ∈ A ∧ ¬bad z.2} =
          𝒟[(impl₂ t).run s₀] {z | z ∈ A ∧ ¬bad z.2}
        rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
        exact h_agree t s₀ hb (· ∈ A)
      rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
      calc ∫⁻ us, Pr{let z ← (simulateQ impl₁ (k us.1)).run us.2}[p z ∧ ¬bad z.2]
            ∂𝒟[(impl₁ t).run s₀]
          = ∫⁻ us, G.indicator (fun us =>
              Pr{let z ← (simulateQ impl₂ (k us.1)).run us.2}[p z ∧ ¬bad z.2]) us
              ∂𝒟[(impl₁ t).run s₀] := by
            refine lintegral_congr fun us => ?_
            rw [hcont impl₁ h_mono₁ us]
            by_cases hus : us ∈ G
            · rw [Set.indicator_of_mem hus, Set.indicator_of_mem hus, ih us.1 us.2]
            · rw [Set.indicator_of_notMem hus, Set.indicator_of_notMem hus]
        _ = ∫⁻ us, Pr{let z ← (simulateQ impl₂ (k us.1)).run us.2}[p z ∧ ¬bad z.2]
              ∂(𝒟[(impl₁ t).run s₀].restrict G) :=
            lintegral_indicator MeasurableSet.of_discrete _
        _ = ∫⁻ us, Pr{let z ← (simulateQ impl₂ (k us.1)).run us.2}[p z ∧ ¬bad z.2]
              ∂(𝒟[(impl₂ t).run s₀].restrict G) := by rw [hrestrict]
        _ = ∫⁻ us, Pr{let z ← (simulateQ impl₂ (k us.1)).run us.2}[p z ∧ ¬bad z.2]
              ∂𝒟[(impl₂ t).run s₀] := by
            rw [← lintegral_indicator MeasurableSet.of_discrete]
            exact lintegral_congr fun us => (hcont impl₂ h_mono₂ us).symm

/-- Two simulations whose handlers agree on good-to-good steps and keep bad states bad end in a
bad state with the same probability. -/
theorem prEvent_simulateQ_run_bad_eq
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] =
      Pr{let z ← (simulateQ impl₂ oa).run s₀}[bad z.2] := by
  have hgood := prEvent_simulateQ_run_and_not_bad_eq impl₁ impl₂ bad h_agree h_mono₁ h_mono₂
    oa s₀ fun _ => True
  simp only [true_and] at hgood
  have h₁ := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ impl₁ oa).run s₀)
    fun z => bad z.2
  have h₂ := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ impl₂ oa).run s₀)
    fun z => bad z.2
  rw [OracleComp.prEvent_true_eq_one] at h₁ h₂
  have hne : Pr{let z ← (simulateQ impl₂ oa).run s₀}[¬bad z.2] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  rw [ENNReal.eq_sub_of_add_eq (hgood ▸ hne) h₁, ENNReal.eq_sub_of_add_eq hne h₂, hgood]

/-- Computations over flagged outputs that give each unflagged output the same mass agree on every
event of unflagged outputs. This supplies the good-to-good agreement of
`prEvent_simulateQ_run_bad_eq` and `measureETVDist_simulateQ_run_le_prEvent_bad` for the flag
`fun p => p.2 = true` from per-output agreement. -/
theorem prEvent_and_not_flag_eq_of_forall_prEvent_eq [∀ t, Finite (spec'.Range t)] {β : Type}
    {mx my : OracleComp spec' (β × σ × Bool)}
    (h : ∀ b s, Pr{let z ← mx}[z = (b, s, false)] = Pr{let z ← my}[z = (b, s, false)])
    (q : β × σ × Bool → Prop) :
    Pr{let z ← mx}[q z ∧ ¬z.2.2 = true] = Pr{let z ← my}[q z ∧ ¬z.2.2 = true] := by
  classical
  rw [OracleComp.prEvent_eq_tsum_ite, OracleComp.prEvent_eq_tsum_ite]
  refine tsum_congr fun z => ?_
  obtain ⟨b, s, f⟩ := z
  by_cases hq : q (b, s, f) ∧ ¬f = true
  · obtain rfl : f = false := by simpa using hq.2
    rw [ite_eq_left hq, ite_eq_left hq, h]
  · rw [ite_eq_right hq, ite_eq_right hq]

/-- A stateful handler read as a specification of the queries it answers: a query in a state is
worth the expectation of its continuation over the handler's answer and next state. -/
noncomputable def handlerSpec (impl : QueryImpl spec (StateT σ (OracleComp spec'))) :
    PFunctor.OpSpec spec.toPFunctor (σ → ℝ≥0∞) :=
  PFunctor.OpSpec.statePullback (P := spec.toPFunctor) (Q := spec'.toPFunctor) impl
    (@PFunctor.OpSpec.lintegral spec'.toPFunctor (fun _ => ⊤) OracleSpec.AnswerMeasure.toMeasure)

theorem handlerSpec_apply (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (t : ι)
    (k : spec.Range t → σ → ℝ≥0∞) (s : σ) :
    handlerSpec impl t k s = wp ((impl t).run s) fun z => k z.1 z.2 :=
  (wp_eq_wpFold _ _).symm

theorem wpFold_handlerSpec (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (oa : OracleComp spec α) (post : α → σ → ℝ≥0∞) (s : σ) :
    PFunctor.FreeM.wpFold (handlerSpec impl) oa post s =
      wp ((simulateQ impl oa).run s) fun z => post z.1 z.2 := by
  rw [wp_eq_wpFold]
  exact (PFunctor.FreeM.wpFold_run_liftM (P := spec.toPFunctor) (Q := spec'.toPFunctor) impl _ oa
    post s).symm

theorem handlerSpec_monotone (impl : QueryImpl spec (StateT σ (OracleComp spec'))) :
    (handlerSpec impl).Monotone := by
  let : ∀ a, MeasurableSpace (spec'.toPFunctor.B a) := fun _ => ⊤
  exact PFunctor.OpSpec.statePullback_monotone _ (PFunctor.OpSpec.lintegral_mono _)

theorem handlerSpec_additive (impl : QueryImpl spec (StateT σ (OracleComp spec'))) :
    (handlerSpec impl).Additive := by
  let : ∀ a, MeasurableSpace (spec'.toPFunctor.B a) := fun _ => ⊤
  have : ∀ a, DiscreteMeasurableSpace (spec'.toPFunctor.B a) := fun _ => ⟨fun _ => trivial⟩
  exact PFunctor.OpSpec.statePullback_additive _ (PFunctor.OpSpec.lintegral_additive _)

theorem handlerSpec_const (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (t : ι)
    (c : ℝ≥0∞) (s : σ) : handlerSpec impl t (fun _ _ => c) s = c := by
  rw [handlerSpec_apply, wp_const]

/-- The value of what is left under a handler is at most one for a postcondition at most one. -/
theorem wpFold_handlerSpec_le_one (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (oa : OracleComp spec α) {post : α → σ → ℝ≥0∞} (hpost : ∀ a s, post a s ≤ 1) (s : σ) :
    PFunctor.FreeM.wpFold (handlerSpec impl) oa post s ≤ 1 := by
  rw [wpFold_handlerSpec]
  calc wp ((simulateQ impl oa).run s) (fun z => post z.1 z.2)
      ≤ wp ((simulateQ impl oa).run s) (fun _ => 1) :=
        wp_mono _ fun z : α × σ => hpost z.1 z.2
    _ = 1 := wp_const _ 1

/-- A postcondition at most one gains at most the total variation between two computations. -/
theorem wp_le_wp_add_of_measureETVDist_le {X : Type} (m₁ m₂ : OracleComp spec' X) {ε : ℝ≥0∞}
    (h : letI : MeasurableSpace X := ⊤
      measureETVDist m₁ m₂ ≤ ε) (k : X → ℝ≥0∞) (hk : ∀ z, k z ≤ 1) :
    wp m₂ k ≤ wp m₁ k + ε := by
  let : MeasurableSpace X := ⊤
  rw [wp_eq_lintegral _ _ Measurable.of_discrete, wp_eq_lintegral _ _ Measurable.of_discrete]
  refine (Measure.lintegral_le_add_statEDist _ _ _ Measurable.of_discrete hk).trans
    (add_le_add_right ?_ _)
  rw [Measure.statEDist_comm]
  exact h

open Classical in
/-- Two computations that give every event the same probability away from `bad` give the same
expectation to a postcondition that is one on `bad`. -/
theorem wp_ite_bad_eq_of_agree {X : Type} (m₁ m₂ : OracleComp spec' X) (bad : X → Prop)
    (h : ∀ q : X → Prop, Pr{let z ← m₁}[q z ∧ ¬bad z] = Pr{let z ← m₂}[q z ∧ ¬bad z])
    (k : X → ℝ≥0∞) :
    wp m₁ (fun z => if bad z then 1 else k z) = wp m₂ (fun z => if bad z then 1 else k z) := by
  let : MeasurableSpace X := ⊤
  have hres : (𝒟[m₁]).restrict {z | ¬bad z} = (𝒟[m₂]).restrict {z | ¬bad z} := by
    refine Measure.ext fun B _ => ?_
    rw [Measure.restrict_apply MeasurableSet.of_discrete,
      Measure.restrict_apply MeasurableSet.of_discrete]
    have h₁ := prEvent_eq_evalDist m₁ (fun z => z ∈ B ∧ ¬bad z) Measurable.of_discrete
    have h₂ := prEvent_eq_evalDist m₂ (fun z => z ∈ B ∧ ¬bad z) Measurable.of_discrete
    exact h₁.symm.trans ((h (· ∈ B)).trans h₂)
  have hval : ∀ m : OracleComp spec' X, wp m (fun z => if bad z then 1 else k z) =
      ∫⁻ z, (if bad z then 1 else k z) ∂(𝒟[m]).restrict {z | ¬bad z} +
        (1 - (𝒟[m]).restrict {z | ¬bad z} Set.univ) := by
    intro m
    rw [wp_eq_lintegral _ _ Measurable.of_discrete,
      ← lintegral_add_compl _ (MeasurableSet.of_discrete : MeasurableSet {z | ¬bad z})]
    congr 1
    rw [setLIntegral_congr_fun (g := fun _ => 1) MeasurableSet.of_discrete
        (fun z hz => ite_eq_left (not_not.1 hz)),
      setLIntegral_one, prob_compl_eq_one_sub MeasurableSet.of_discrete,
      Measure.restrict_apply_univ]
  rw [hval m₁, hval m₂, hres]

open Classical in
/-- **Two handlers, up to a bad state.** At each query `t` from each good state `s`, suppose a
postcondition at most one is worth, under the second handler, at most `ε t s` more than under the
first handler when the first sees one on bad next states. If the first handler keeps bad states
bad, the two runs of a computation are within the expected sum of `ε` over the queries the first
run makes before its state turns bad, plus the probability that the first run ends in a bad
state. -/
theorem measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad_of_wp_le
    [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (ε : ι → σ → ℝ≥0∞)
    (h_step : ∀ t s, ¬bad s → ∀ k : spec.Range t × σ → ℝ≥0∞, (∀ z, k z ≤ 1) →
      wp ((impl₂ t).run s) k ≤
        wp ((impl₁ t).run s) (fun z => if bad z.2 then 1 else k z) + ε t s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      PFunctor.FreeM.cursorSumUntil (handlerSpec impl₁) oa (fun _ s => decide (bad s))
        (fun cursor => PFunctor.FreeM.headCharge ε cursor.residual) (fun _ _ => 0) s₀ +
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  set slack := PFunctor.FreeM.cursorSumUntil (handlerSpec impl₁) oa (fun _ s => decide (bad s))
    (fun cursor => PFunctor.FreeM.headCharge ε cursor.residual) (fun _ _ => 0) s₀ with hslack
  -- every event is at most `slack + Pr[bad]` more likely in the second run
  have key : ∀ p : α × σ → Prop, Pr{let z ← (simulateQ impl₂ oa).run s₀}[p z] ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[p z] +
        (slack + Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2]) := by
    intro p
    have hpost : ∀ (a : α) (s : σ), (if p (a, s) then (1 : ℝ≥0∞) else 0) ≤ 1 := fun a s => by
      split_ifs <;> simp
    have hcmp := PFunctor.FreeM.wpFold_le_wpFold_add_cursorSumUntil
      (handlerSpec_monotone impl₁) (handlerSpec_additive impl₁) (handlerSpec impl₂)
      (fun a s => if p (a, s) then (1 : ℝ≥0∞) else 0) oa (fun _ s => decide (bad s))
      (fun cursor => PFunctor.FreeM.headCharge ε cursor.residual) (fun _ _ => 1)
      (fun t next _ s hs => by
        have h := h_step t s (of_decide_eq_false hs) (fun z => PFunctor.FreeM.wpFold
          (handlerSpec impl₂) (next z.1) (fun a s => if p (a, s) then (1 : ℝ≥0∞) else 0) z.2)
          fun z => wpFold_handlerSpec_le_one impl₂ (next z.1) hpost z.2
        rw [handlerSpec_apply, handlerSpec_apply]
        change _ ≤ _ + ε t s
        simpa only [decide_eq_true_eq] using h)
      s₀ fun _ => wpFold_handlerSpec_le_one impl₂ oa hpost s₀
    rw [PFunctor.FreeM.cursorSumUntil_eq_add (handlerSpec_additive impl₁), wpFold_handlerSpec,
      wpFold_handlerSpec, ← prEvent_eq_wp_indicator, ← prEvent_eq_wp_indicator] at hcmp
    refine hcmp.trans (add_le_add_right (add_le_add_right ?_ _) _)
    refine (PFunctor.FreeM.cursorSumUntil_const_le_wpFold (handlerSpec_monotone impl₁)
      (fun s => decide (bad s)) 1 (fun t k s hs hk => ?_) oa s₀).trans_eq ?_
    · rw [handlerSpec_apply, ← prEvent_eq_one_of_forall_mem_support _ _
        (h_mono₁ t s (of_decide_eq_true hs)), prEvent_eq_wp_indicator]
      refine wp_mono _ fun z => ?_
      split_ifs with hz
      · exact hk z.1 z.2 (decide_eq_true hz)
      · exact zero_le
    · rw [wpFold_handlerSpec, prEvent_eq_wp_indicator]
      simp
  refine iSup_le fun A => ?_
  have hA (impl : QueryImpl spec (StateT σ (OracleComp spec'))) :
      𝒟[(simulateQ impl oa).run s₀] A.val =
        Pr{let z ← (simulateQ impl oa).run s₀}[z ∈ A.val] := by
    have h := prEvent_eq_evalDist ((simulateQ impl oa).run s₀) (· ∈ A.val) A.property.mem
    rw [Set.ofPred_mem_eq] at h
    exact h.symm
  rw [hA impl₁, hA impl₂]
  refine ENNReal.absDiff_le_iff.2 ⟨?_, key _⟩
  have hc := key fun z => ¬z ∈ A.val
  rw [prEvent_not_eq_one_sub, prEvent_not_eq_one_sub] at hc
  have hfin : 1 - Pr{let z ← (simulateQ impl₁ oa).run s₀}[z ∈ A.val] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  calc Pr{let z ← (simulateQ impl₁ oa).run s₀}[z ∈ A.val] +
        (1 - Pr{let z ← (simulateQ impl₁ oa).run s₀}[z ∈ A.val]) = 1 :=
        add_tsub_cancel_of_le (prEvent_le_one _)
    _ = Pr{let z ← (simulateQ impl₂ oa).run s₀}[z ∈ A.val] +
        (1 - Pr{let z ← (simulateQ impl₂ oa).run s₀}[z ∈ A.val]) :=
        (add_tsub_cancel_of_le (prEvent_le_one _)).symm
    _ ≤ Pr{let z ← (simulateQ impl₂ oa).run s₀}[z ∈ A.val] +
        (1 - Pr{let z ← (simulateQ impl₁ oa).run s₀}[z ∈ A.val] +
          (slack + Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2])) :=
        add_le_add_right hc _
    _ = _ := by ring

open Classical in
/-- **Two handlers within total variation, up to a bad state.** If the handlers are within total
variation `ε t s` on each query `t` from each good state `s`, and the first keeps bad states bad,
then the two runs of a computation are within the expected sum of `ε` over the queries the first
run makes before its state turns bad, plus the probability that the first run ends in a bad
state. -/
theorem measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (ε : ι → σ → ℝ≥0∞)
    (h_step : ∀ t s, ¬bad s →
      letI : MeasurableSpace (spec.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε t s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      PFunctor.FreeM.cursorSumUntil (handlerSpec impl₁) oa (fun _ s => decide (bad s))
        (fun cursor => PFunctor.FreeM.headCharge ε cursor.residual) (fun _ _ => 0) s₀ +
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad_of_wp_le impl₁ impl₂ bad ε
    (fun t s hs k hk => (wp_le_wp_add_of_measureETVDist_le _ _ (h_step t s hs) k hk).trans
      (add_le_add_left (wp_mono _ fun z => by split_ifs <;> [exact hk z; exact le_rfl]) _))
    h_mono₁ oa s₀

/-- **Identical until bad**, the statement of `measureETVDist_simulateQ_run_le_prEvent_bad`
without the hypothesis that the second handler keeps bad states bad: handlers that give every
event the same probability on steps between good states are a case of the comparison up to a bad
state with no charge. -/
theorem measureETVDist_simulateQ_run_le_prEvent_bad_of_left_mono [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  classical
  refine (measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad_of_wp_le impl₁ impl₂
    bad (fun _ _ => 0) (fun t s hs k hk => ?_) h_mono₁ oa s₀).trans_eq ?_
  · rw [add_zero, wp_ite_bad_eq_of_agree _ _ (fun z : spec.Range t × σ => bad z.2)
      (h_agree t s hs)]
    exact wp_mono _ fun z => by split_ifs <;> [exact hk z; exact le_rfl]
  · rw [PFunctor.FreeM.cursorSumUntil_eq_zero (fun t s => handlerSpec_const impl₁ t 0 s) oa _ _ _
      (fun cursor s => by cases cursor.residual <;> rfl) (fun _ _ => rfl) s₀, zero_add]


/-- Two simulations whose handlers agree on good-to-good steps and keep bad states bad have
output-state pairs within the probability of ending in a bad state in total variation. -/
theorem measureETVDist_simulateQ_run_le_prEvent_bad [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  have h := measureETVDist_map_le_prEvent_of_agree ((simulateQ impl₁ oa).run s₀)
    ((simulateQ impl₂ oa).run s₀) id (fun z => bad z.2)
    (prEvent_simulateQ_run_and_not_bad_eq impl₁ impl₂ bad h_agree h_mono₁ h_mono₂ oa s₀)
    (prEvent_simulateQ_run_bad_eq impl₁ impl₂ bad h_agree h_mono₁ h_mono₂ oa s₀).ge
  rwa [id_map, id_map] at h

/-- **Identical until bad.** Suppose `impl₁` and `impl₂` give every event the same probability
on steps between good states, and keep bad states bad. Then for every computation `oa` and
starting state `s₀`, the outputs of the two runs are within total variation distance the
probability that the first run ends in a bad state.

Both handlers must keep bad states bad: otherwise one could enter a bad state, diverge, and
return to a good state, giving different outputs with no final bad mass. -/
theorem measureETVDist_simulateQ_run'_le_prEvent_bad [MeasurableSpace α]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_map_le_prEvent_of_agree _ _ Prod.fst (fun z => bad z.2)
    (prEvent_simulateQ_run_and_not_bad_eq impl₁ impl₂ bad h_agree h_mono₁ h_mono₂ oa s₀)
    (prEvent_simulateQ_run_bad_eq impl₁ impl₂ bad h_agree h_mono₁ h_mono₂ oa s₀).ge

/-- **Identical until bad** for handlers whose runs coincide off bad input states. -/
theorem measureETVDist_simulateQ_run'_le_prEvent_bad_of_run_eq [MeasurableSpace α]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → (impl₁ t).run s = (impl₂ t).run s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_simulateQ_run'_le_prEvent_bad impl₁ impl₂ bad
    (fun t s hs q => by rw [h_agree t s hs]) h_mono₁ h_mono₂ oa s₀

/-- **Identical until bad** for handlers equal in distribution off bad input states. -/
theorem measureETVDist_simulateQ_run'_le_prEvent_bad_of_evalDistEq [MeasurableSpace α]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → (impl₁ t).run s =ᵈ (impl₂ t).run s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_simulateQ_run'_le_prEvent_bad impl₁ impl₂ bad
    (fun t s hs _ => (h_agree t s hs).prEvent_eq _) h_mono₁ h_mono₂ oa s₀

/-! ## ε-perturbed identical until bad

The handlers may differ by total variation `ε`, measured in the discrete structure on their
answer-state pairs, on each query in a charged set `S` from a good state, and must coincide on
the other queries from good states. A computation making at most `qS` charged queries then keeps
the two runs within `qS * ε` plus the probability of ending in a bad state. With no bad states,
`measureETVDist_simulateQ_run_le_queryBoundP_mul` gives the bound `qS * ε` alone. -/

section epsilon

variable {κ : Type} {specκ : OracleSpec.{0, 0} κ}

/-- **ε-perturbed identical until bad**, on output-state pairs from any starting state. The
handlers differ by at most `ε` in total variation on each charged query (`S t`) from a good
state, agree on the other queries from good states, and `impl₁` keeps bad states bad. If `oa`
makes at most `qS` charged queries, the two runs are within `qS * ε` plus the probability that the
first run ends in a bad state. -/
theorem measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad
    [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl specκ (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (S : κ → Prop) [DecidablePred S] {ε : ℝ≥0∞}
    (h_step_S : ∀ t, S t → ∀ s, ¬bad s →
      letI : MeasurableSpace (specκ.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε)
    (h_step_nS : ∀ t, ¬S t → ∀ s, ¬bad s → (impl₁ t).run s = (impl₂ t).run s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp specκ α) {qS : ℕ} (h_qb : oa.IsQueryBoundP S qS) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      qS * ε + Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  classical
  refine (measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad impl₁ impl₂ bad
    (fun t _ => if S t then ε else 0) (fun t s hs => ?_) h_mono₁ oa s₀).trans
    (add_le_add_left ?_ _)
  · split_ifs with hS
    · exact h_step_S t hS s hs
    · simp only [h_step_nS t hS s hs, measureETVDist_self, le_refl]
  · refine PFunctor.FreeM.cursorSumUntil_headCharge_le_of_isRollBound (B := ℕ)
      (handlerSpec_monotone impl₁) (fun t qb => ¬S t ∨ 0 < qb)
      (fun t qb => if S t then qb - 1 else qb) (fun s => decide (bad s))
      (fun t _ => if S t then ε else 0) (fun (qb : ℕ) _ => (qb : ℝ≥0∞) * ε)
      (fun t qb s hcan _ => ?_) oa qS h_qb s₀
    rw [handlerSpec_const]
    split_ifs with hS
    · obtain ⟨qb, rfl⟩ : ∃ qb', qb = qb' + 1 :=
        ⟨qb - 1, (Nat.sub_add_cancel (hcan.resolve_left (not_not.2 hS))).symm⟩
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    · rw [zero_add]

/-- **ε-perturbed identical until bad**, on outputs. -/
theorem measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad [MeasurableSpace α]
    (impl₁ impl₂ : QueryImpl specκ (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (S : κ → Prop) [DecidablePred S] {ε : ℝ≥0∞}
    (h_step_S : ∀ t, S t → ∀ s, ¬bad s →
      letI : MeasurableSpace (specκ.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε)
    (h_step_nS : ∀ t, ¬S t → ∀ s, ¬bad s → (impl₁ t).run s = (impl₂ t).run s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp specκ α) {qS : ℕ} (h_qb : oa.IsQueryBoundP S qS) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      qS * ε + Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  let : MeasurableSpace (α × σ) := ⊤
  simp only [StateT.run'_eq]
  exact (measureETVDist_map_le _ _ Prod.fst Measurable.of_discrete).trans
    (measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad impl₁ impl₂ bad S
      h_step_S h_step_nS h_mono₁ oa h_qb s₀)

/-- **Query-bounded total-variation budget.** Handlers that differ by `ε` on each charged query
and coincide on the others keep the runs of a computation making at most `qS` charged queries
within `qS * ε`. -/
theorem measureETVDist_simulateQ_run_le_queryBoundP_mul [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl specκ (StateT σ (OracleComp spec')))
    (S : κ → Prop) [DecidablePred S] {ε : ℝ≥0∞}
    (h_step_S : ∀ t, S t → ∀ s,
      letI : MeasurableSpace (specκ.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε)
    (h_step_nS : ∀ t, ¬S t → ∀ s, (impl₁ t).run s = (impl₂ t).run s)
    (oa : OracleComp specκ α) {qS : ℕ} (h_qb : oa.IsQueryBoundP S qS) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤ qS * ε := by
  have h := measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad impl₁ impl₂
    (fun _ => False) S (fun t hS s _ => h_step_S t hS s) (fun t hS s _ => h_step_nS t hS s)
    (fun _ _ h => h.elim) oa h_qb s₀
  rwa [prEvent_eq_zero_of_forall_not _ _ fun _ h => h, add_zero] at h

end epsilon

end OracleComp.ProgramLogic.Relational
