import VCVio.ProgramLogic.Relational.SimulateQ
import PolyFun.PFunctor.Free.Measure.Positions
import PolyFun.PFunctor.Free.WP.StatePullback

/-!
# Port (spike): identical until bad, from the comparison of two specifications up to a stop

A stateful handler `impl : QueryImpl spec (StateT σ (OracleComp spec'))` reads each query of
`spec` in a state: `handlerSpec impl t k s` is the expectation of `k` over the answer and next
state of `(impl t).run s`. Folding it over a computation is the expectation of the simulated run
(`wpFold_handlerSpec`). Two handlers are then two specifications of one computation, and
`PFunctor.FreeM.wpFold_le_wpFold_add_cursorSumUntil` compares them up to the first bad state.
-/

open MeasureTheory OracleSpec OracleComp ENNReal

namespace OracleComp.ProgramLogic.Relational

universe u u'

variable {ι : Type u} {spec : OracleSpec.{u, 0} ι} {ι' : Type u'} {spec' : OracleSpec.{u', 0} ι'}
  [AnswerMeasure spec'] {α σ : Type}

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
      𝒟[(simulateQ impl oa).run s₀] A.1 = Pr{let z ← (simulateQ impl oa).run s₀}[z ∈ A.1] := by
    have h := prEvent_eq_evalDist ((simulateQ impl oa).run s₀) (· ∈ A.1) A.2.mem
    rw [Set.ofPred_mem_eq] at h
    exact h.symm
  rw [hA impl₁, hA impl₂]
  refine ENNReal.absDiff_le_iff.2 ⟨?_, key _⟩
  have hc := key fun z => ¬z ∈ A.1
  rw [prEvent_not_eq_one_sub, prEvent_not_eq_one_sub] at hc
  have hfin : 1 - Pr{let z ← (simulateQ impl₁ oa).run s₀}[z ∈ A.1] ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top tsub_le_self
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  calc Pr{let z ← (simulateQ impl₁ oa).run s₀}[z ∈ A.1] +
        (1 - Pr{let z ← (simulateQ impl₁ oa).run s₀}[z ∈ A.1]) = 1 :=
        add_tsub_cancel_of_le (prEvent_le_one _)
    _ = Pr{let z ← (simulateQ impl₂ oa).run s₀}[z ∈ A.1] +
        (1 - Pr{let z ← (simulateQ impl₂ oa).run s₀}[z ∈ A.1]) :=
        (add_tsub_cancel_of_le (prEvent_le_one _)).symm
    _ ≤ Pr{let z ← (simulateQ impl₂ oa).run s₀}[z ∈ A.1] +
        (1 - Pr{let z ← (simulateQ impl₁ oa).run s₀}[z ∈ A.1] +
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
theorem measureETVDist_simulateQ_run_le_prEvent_bad_of_positions [MeasurableSpace (α × σ)]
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

section charged

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

/-- **ε-perturbed identical until bad**, the statement of
`measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad`, as a case of the comparison up
to a bad state: the charge is `ε` on a charged query and zero elsewhere, and a computation with at
most `qS` charged queries pays at most `qS * ε`. -/
theorem measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad_of_positions
    [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (S : ι → Prop) [DecidablePred S] {ε : ℝ≥0∞}
    (h_step_S : ∀ t, S t → ∀ s, ¬bad s →
      letI : MeasurableSpace (spec.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε)
    (h_step_nS : ∀ t, ¬S t → ∀ s, ¬bad s → (impl₁ t).run s = (impl₂ t).run s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) {qS : ℕ} (h_qb : oa.IsQueryBoundP S qS) (s₀ : σ) :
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

section stateDependent

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} [AnswerMeasure spec']

/-- The expected query slack is the sum, over the queries a run makes before its bad flag is set,
of the slack of each charged query. Under a bound on the charged queries the sum is at most
`expectedQuerySlack`, whose recursion also tracks the budget. -/
theorem cursorSumUntil_le_expectedQuerySlack
    (impl : QueryImpl spec (StateT (σ × Bool) (OracleComp spec')))
    (S : ι → Prop) [DecidablePred S] (ε : σ → ℝ≥0∞) :
    (oa : PFunctor.FreeM spec.toPFunctor α) → (qS : ℕ) →
    PFunctor.FreeM.IsRollBound oa qS (fun t qb => ¬S t ∨ 0 < qb)
      (fun t qb => if S t then qb - 1 else qb) → (p : σ × Bool) →
    PFunctor.FreeM.cursorSumUntil (handlerSpec impl) oa (fun _ p => p.2)
      (fun cursor => PFunctor.FreeM.headCharge (fun t p => if S t then ε p.1 else 0)
        cursor.residual) (fun _ _ => 0) p ≤
      expectedQuerySlack impl S ε oa qS p
  | .pure _, _, _, (_, false) => le_rfl
  | .pure _, _, _, (_, true) => le_rfl
  | .liftBind _ _, _, _, (_, true) => le_rfl
  | .liftBind t next, qS, h_qb, (s, false) => by
    obtain ⟨h_can, h_cont⟩ := (PFunctor.FreeM.isRollBound_liftBind_iff t next qS _ _).1 h_qb
    rw [PFunctor.FreeM.cursorSumUntil_liftBind_of_not_stop _ _ _ rfl, handlerSpec_apply]
    change _ ≤ expectedQuerySlackStep impl S ε t
      (fun u => expectedQuerySlack impl S ε (next u)) qS (s, false)
    by_cases hS : S t
    · rw [expectedQuerySlackStep_costly_pos _ _ _ _ _ _ _ hS (h_can.resolve_left (not_not.2 hS))]
      refine add_le_add ?_ (wp_mono _ fun z => ?_)
      · change (if S t then ε s else 0) ≤ ε s
        simp only [hS, ↓reduceIte, le_refl]
      · have h := h_cont z.1
        simp only [hS, ↓reduceIte] at h
        exact cursorSumUntil_le_expectedQuerySlack impl S ε (next z.1) (qS - 1) h z.2
    · rw [expectedQuerySlackStep_free _ _ _ _ _ _ _ hS]
      have h0 : PFunctor.FreeM.headCharge (fun t (p : σ × Bool) => if S t then ε p.1 else 0)
          (PFunctor.FreeM.liftBind t next : PFunctor.FreeM spec.toPFunctor α) (s, false) = 0 := by
        change (if S t then ε s else 0) = 0
        simp only [hS, ↓reduceIte]
      rw [PFunctor.FreeM.Cursor.residual_root, h0, zero_add]
      refine wp_mono _ fun z => ?_
      have h := h_cont z.1
      simp only [hS, ↓reduceIte] at h
      exact cursorSumUntil_le_expectedQuerySlack impl S ε (next z.1) qS h z.2

/-- **State-dependent ε-perturbed identical until bad**, the statement of
`measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad`, as a case of the comparison
up to a bad state. -/
theorem measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad_of_positions
    [MeasurableSpace (α × σ × Bool)]
    (impl₁ impl₂ : QueryImpl spec (StateT (σ × Bool) (OracleComp spec')))
    (chargedQuery : ι → Prop) [DecidablePred chargedQuery]
    (querySlack : σ → ℝ≥0∞)
    (h_step_charged : ∀ (t : ι), chargedQuery t → ∀ (s : σ),
      letI : MeasurableSpace (spec.Range t × σ × Bool) := ⊤
      measureETVDist ((impl₁ t).run (s, false)) ((impl₂ t).run (s, false)) ≤ querySlack s)
    (h_step_uncharged : ∀ (t : ι), ¬ chargedQuery t → ∀ (s : σ),
      (impl₁ t).run (s, false) = (impl₂ t).run (s, false))
    (h_mono₁ : ∀ (t : ι) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl₁ t).run p), z.2.2 = true)
    (oa : OracleComp spec α) {queryBudget : ℕ}
    (h_qb : oa.IsQueryBoundP chargedQuery queryBudget) (p : σ × Bool) :
    measureETVDist ((simulateQ impl₁ oa).run p) ((simulateQ impl₂ oa).run p) ≤
      expectedQuerySlack impl₁ chargedQuery querySlack oa queryBudget p +
        Pr{let z ← (simulateQ impl₁ oa).run p}[z.2.2 = true] := by
  refine (measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad impl₁ impl₂
    (fun p => p.2 = true) (fun t p => if chargedQuery t then querySlack p.1 else 0)
    (fun t p hp => ?_) h_mono₁ oa p).trans (add_le_add_left ?_ _)
  · obtain ⟨s, b⟩ := p
    obtain rfl : b = false := by simpa using hp
    split_ifs with hS
    · exact h_step_charged t hS s
    · simp only [h_step_uncharged t hS s, measureETVDist_self, le_refl]
  · have h := cursorSumUntil_le_expectedQuerySlack impl₁ chargedQuery querySlack oa queryBudget
      h_qb p
    simpa using h

end stateDependent

end charged

end OracleComp.ProgramLogic.Relational

/-! ## The ported statements are the original statements -/

open OracleComp.ProgramLogic.Relational in
example {ι' : Type u'} {spec' : OracleSpec.{u', 0} ι'} {α σ : Type} [AnswerMeasure spec']
    {κ : Type} {specκ : OracleSpec.{0, 0} κ} :
    type_of% (@measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad
      ι' spec' α σ _ κ specκ) :=
  measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad_of_positions

open OracleComp.ProgramLogic.Relational in
example {ι : Type} {spec : OracleSpec.{0, 0} ι} {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    [AnswerMeasure spec'] {α σ : Type} :
    type_of% (@measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad
      ι spec ι' spec' _ α σ) :=
  measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad_of_positions

open OracleComp.ProgramLogic.Relational in
example : type_of% @measureETVDist_simulateQ_run_le_prEvent_bad :=
  fun impl₁ impl₂ bad h_agree h_mono₁ _ oa s₀ =>
    measureETVDist_simulateQ_run_le_prEvent_bad_of_positions impl₁ impl₂ bad h_agree h_mono₁ oa s₀

#print axioms OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad
#print axioms OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_prEvent_bad_of_positions
#print axioms OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad_of_positions
#print axioms OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad_of_positions
