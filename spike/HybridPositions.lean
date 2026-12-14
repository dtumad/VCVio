import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.GenericLift
import VCVio.ProgramLogic.Unary.HoareTriple
import PolyFun.PFunctor.Free.Cursor.Calls

/-!
# Port (spike): the per-query IND-CPA hybrid, from cuts of the adversary's program

Two handlers that answer the queries outside a set `charged` alike are two specifications of one
computation that agree off `charged`. `PFunctor.FreeM.wpFold_add_sum_wpFold_takeUntil_atCallOf`
compares them one charged call at a time: summand `k` cuts the computation before charged call `k`,
answers the queries before the cut by the first handler and the queries after the call by the
second (`OracleComp.ProgramLogic.cutValue`).

For IND-CPA the two handlers are the left and the right challenge oracle. The cut before challenge
query `k` with that query answered right is hybrid `k`, and with it answered left is hybrid
`k + 1`. The fixed-branch one-time experiment of `AsymmEncAlg.IND_CPA_stepAdversary` is such a cut,
so the one-time-to-many-time lift follows with no hybrid oracle that counts queries in a state.
-/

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

namespace OracleComp.ProgramLogic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
  [AnswerMeasure spec'] {α : Type}

/-! ## A handler as a specification -/

/-- A handler read as a specification of the queries it answers: a query is worth the expectation
of its continuation over the handler's answer. -/
noncomputable def implSpec (impl : QueryImpl spec (OracleComp spec')) :
    PFunctor.OpSpec spec.toPFunctor ℝ≥0∞ :=
  PFunctor.OpSpec.pullback (P := spec.toPFunctor) (Q := spec'.toPFunctor) impl
    (@PFunctor.OpSpec.lintegral spec'.toPFunctor (fun _ => ⊤) OracleSpec.AnswerMeasure.toMeasure)

theorem implSpec_apply (impl : QueryImpl spec (OracleComp spec')) (t : ι)
    (k : spec.Range t → ℝ≥0∞) : implSpec impl t k = wp (impl t) k :=
  (wp_eq_wpFold _ _).symm

/-- Folding a handler's specification over a computation is the expectation of the simulated
run. -/
theorem wpFold_implSpec (impl : QueryImpl spec (OracleComp spec')) (oa : OracleComp spec α)
    (post : α → ℝ≥0∞) :
    PFunctor.FreeM.wpFold (implSpec impl) oa post = wp (simulateQ impl oa) post := by
  rw [wp_eq_wpFold]
  exact (PFunctor.FreeM.wpFold_liftM (P := spec.toPFunctor) (Q := spec'.toPFunctor) impl _ oa
    post).symm

theorem implSpec_additive (impl : QueryImpl spec (OracleComp spec')) :
    (implSpec impl).Additive := fun t k₁ k₂ => by
  rw [implSpec_apply, implSpec_apply, implSpec_apply, wp_add]

/-! ## The value of a computation cut before a charged call -/

/-- The value of `oa` cut before call `k` of the queries in `charged`: the queries before the cut
are answered by `impl₀`, the call at the cut by `impl`, and the queries after it by `impl₁`. A run
that ends before the cut is worth `post` of its output. -/
noncomputable def cutValue (impl₀ impl impl₁ : QueryImpl spec (OracleComp spec'))
    (charged : ι → Prop) [DecidablePred charged] (k : ℕ) (oa : OracleComp spec α)
    (post : α → ℝ≥0∞) : ℝ≥0∞ :=
  PFunctor.FreeM.wpFold (implSpec impl₀)
    (PFunctor.FreeM.takeUntil oa (PFunctor.FreeM.Cursor.atCallOf (P := spec.toPFunctor) charged k))
    fun cursor => PFunctor.FreeM.wpFoldHead (implSpec impl) (implSpec impl₁) cursor.residual post

variable (impl₀ impl impl₁ : QueryImpl spec (OracleComp spec')) (charged : ι → Prop)
  [DecidablePred charged]

@[simp]
theorem cutValue_pure (k : ℕ) (a : α) (post : α → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged k (pure a : OracleComp spec α) post = post a :=
  rfl

/-- A cut before charged call `0` at a charged query answers that query by `impl` and the rest by
`impl₁`. -/
theorem cutValue_query_bind_zero {t : ι} (ht : charged t)
    (oa : spec.Range t → OracleComp spec α) (post : α → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged 0 (liftM (spec.query t) >>= oa) post =
      wp (impl t) fun u => wp (simulateQ impl₁ (oa u)) post := by
  rw [← implSpec_apply]
  simp only [← wpFold_implSpec]
  exact congrArg (fun x => PFunctor.FreeM.wpFold (implSpec impl₀) x _)
    (PFunctor.FreeM.takeUntil_liftBind_of_stop
      (PFunctor.FreeM.Cursor.atCallOf_root_zero (P := spec.toPFunctor) charged ht oa))

/-- A cut before charged call `k + 1` at a charged query answers that query by `impl₀` and cuts
what is left before charged call `k`. -/
theorem cutValue_query_bind_succ {t : ι} (ht : charged t) (k : ℕ)
    (oa : spec.Range t → OracleComp spec α) (post : α → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged (k + 1) (liftM (spec.query t) >>= oa) post =
      wp (impl₀ t) fun u => cutValue impl₀ impl impl₁ charged k (oa u) post := by
  rw [← implSpec_apply]
  refine (PFunctor.FreeM.wpFold_takeUntil_liftBind_of_not_stop (implSpec impl₀)
    (PFunctor.FreeM.Cursor.atCallOf_root_succ (P := spec.toPFunctor) charged k t oa) _).trans ?_
  simp only [PFunctor.FreeM.Cursor.atCallOf_down_succ (P := spec.toPFunctor) charged ht]
  rfl

/-- A cut at a query outside `charged` answers that query by `impl₀` and cuts what is left. -/
theorem cutValue_query_bind_of_not {t : ι} (ht : ¬ charged t) (k : ℕ)
    (oa : spec.Range t → OracleComp spec α) (post : α → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged k (liftM (spec.query t) >>= oa) post =
      wp (impl₀ t) fun u => cutValue impl₀ impl impl₁ charged k (oa u) post := by
  rw [← implSpec_apply]
  refine (PFunctor.FreeM.wpFold_takeUntil_liftBind_of_not_stop (implSpec impl₀)
    (PFunctor.FreeM.Cursor.atCallOf_root_of_not (P := spec.toPFunctor) charged ht k oa) _).trans ?_
  simp only [PFunctor.FreeM.Cursor.atCallOf_down_of_not (P := spec.toPFunctor) charged ht]
  rfl

/-- Two handlers that answer the queries outside `charged` alike differ by a sum over the charged
calls of a computation. Summand `k` is the cut before charged call `k`, with that call answered
by `impl₀` on the left and by `impl₁` on the right. -/
theorem wp_simulateQ_add_sum_cutValue (impl₀ impl₁ : QueryImpl spec (OracleComp spec'))
    (hagree : ∀ t, ¬ charged t → impl₁ t = impl₀ t) (oa : OracleComp spec α) (q : ℕ)
    (hq : oa.IsQueryBoundP charged q) (post : α → ℝ≥0∞) :
    wp (simulateQ impl₁ oa) post +
        ∑ k ∈ Finset.range q, cutValue impl₀ impl₀ impl₁ charged k oa post =
      wp (simulateQ impl₀ oa) post +
        ∑ k ∈ Finset.range q, cutValue impl₀ impl₁ impl₁ charged k oa post := by
  rw [← wpFold_implSpec, ← wpFold_implSpec]
  exact PFunctor.FreeM.wpFold_add_sum_wpFold_takeUntil_atCallOf (implSpec_additive impl₀)
    (implSpec impl₁) charged
    (fun t ht => funext fun k => by rw [implSpec_apply, implSpec_apply, hagree t ht]) post oa q hq

end OracleComp.ProgramLogic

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

/-! ## A step adversary defined by the cut

The step adversary above simulates the multi-query adversary by its own recursion. The same
adversary is the run of the left oracle on the adversary's program cut before challenge query
`k`: its state is what is left of the program. -/

/-- The message pair that a computation submits first, if it starts with a challenge query. -/
def IND_CPA_headChallenge [Inhabited M] {α : Type} :
    OracleComp encAlg'.IND_CPA_oracleSpec α → M × M :=
  OracleComp.construct (C := fun _ => M × M) (fun _ => default)
    (fun t _ _ => match t with
      | .inl _ => default
      | .inr mm => mm)

/-- What is left of a computation that starts with a challenge query once that query is answered
by `c`. Any other computation is unchanged. -/
def IND_CPA_afterChallenge {α : Type} (c : C) :
    OracleComp encAlg'.IND_CPA_oracleSpec α → OracleComp encAlg'.IND_CPA_oracleSpec α :=
  OracleComp.construct (C := fun _ => OracleComp encAlg'.IND_CPA_oracleSpec α) (fun a => pure a)
    (fun t oa _ => match t, oa with
      | .inl tu, oa => liftM (encAlg'.IND_CPA_oracleSpec.query (.inl tu)) >>= oa
      | .inr _, oa => oa c)

/-- The one-time adversary that cuts the multi-query adversary before challenge query `k`. It
runs the adversary's program up to the cut against the left oracle, submits the message pair of
the query at the cut, and runs what is left against the right oracle. -/
def IND_CPA_cutAdversary [Inhabited M] (adversary : encAlg'.IND_CPA_Adversary) (k : ℕ) :
    IND_CPA_OneTime_Adversary encAlg' where
  State := PK × OracleComp encAlg'.IND_CPA_oracleSpec Bool
  chooseMessages pk := do
    let cursor ← simulateQ (encAlg'.IND_CPA_queryImpl pk true)
      (PFunctor.FreeM.takeUntil (adversary pk)
        (PFunctor.FreeM.Cursor.atCallOf IND_CPA_isChallenge k) :
        OracleComp encAlg'.IND_CPA_oracleSpec _)
    pure ((IND_CPA_headChallenge cursor.residual).1, (IND_CPA_headChallenge cursor.residual).2,
      pk, cursor.residual)
  distinguish state c :=
    simulateQ (encAlg'.IND_CPA_queryImpl state.1 false) (IND_CPA_afterChallenge c state.2)

/-- Encrypting the branch `b` of the first challenge of a computation and running what is left
against the right oracle reads the first query by the oracle at `b` and the rest by the right
oracle. -/
theorem wp_encrypt_headChallenge_afterChallenge [Inhabited M] (pk : PK) (b : Bool) {α : Type}
    (post : α → ℝ≥0∞) (r : OracleComp encAlg'.IND_CPA_oracleSpec α) :
    wp (encAlg'.encrypt pk
        (if b then (IND_CPA_headChallenge r).1 else (IND_CPA_headChallenge r).2)) (fun c =>
      wp (simulateQ (encAlg'.IND_CPA_queryImpl pk false) (IND_CPA_afterChallenge c r)) post) =
    PFunctor.FreeM.wpFoldHead (implSpec (encAlg'.IND_CPA_queryImpl pk b))
      (implSpec (encAlg'.IND_CPA_queryImpl pk false)) r post := by
  induction r using OracleComp.inductionOn with
  | pure a =>
      change wp _ (fun _ => wp (simulateQ _ (pure a)) post) = post a
      rw [wp_const, simulateQ_pure, wp_pure]
  | query_bind t oa _ =>
      rcases t with tu | mm
      · change wp _ (fun _ => wp (simulateQ (encAlg'.IND_CPA_queryImpl pk false)
            (liftM (encAlg'.IND_CPA_oracleSpec.query (.inl tu)) >>= oa)) post) =
          implSpec (encAlg'.IND_CPA_queryImpl pk b) (.inl tu) fun u =>
            PFunctor.FreeM.wpFold (implSpec (encAlg'.IND_CPA_queryImpl pk false)) (oa u) post
        rw [wp_const, ← wpFold_implSpec, implSpec_apply,
          IND_CPA_queryImpl_eq_of_not_challenge pk b false (.inl tu) fun h => Bool.false_ne_true h,
          ← implSpec_apply]
        rfl
      · change wp (encAlg'.encrypt pk (if b then mm.1 else mm.2)) (fun c =>
            wp (simulateQ (encAlg'.IND_CPA_queryImpl pk false) (oa c)) post) =
          implSpec (encAlg'.IND_CPA_queryImpl pk b) (.inr mm) fun c =>
            PFunctor.FreeM.wpFold (implSpec (encAlg'.IND_CPA_queryImpl pk false)) (oa c) post
        rw [implSpec_apply]
        simp only [wpFold_implSpec]
        rfl

/-- The fixed-branch one-time experiment of the cut adversary at index `k` is, key by key, the
cut of the multi-query adversary before challenge query `k`. -/
theorem wp_IND_CPA_OneTime_Experiment_cutAdversary [Inhabited M]
    (adversary : encAlg'.IND_CPA_Adversary) (k : ℕ) (b : Bool) (post : Bool → ℝ≥0∞) :
    wp (IND_CPA_OneTime_Experiment (IND_CPA_cutAdversary (encAlg' := encAlg') adversary k) b)
        post =
      wp encAlg'.keygen fun x => cutValue (encAlg'.IND_CPA_queryImpl x.1 true)
        (encAlg'.IND_CPA_queryImpl x.1 b) (encAlg'.IND_CPA_queryImpl x.1 false)
        IND_CPA_isChallenge k (adversary x.1) post := by
  unfold IND_CPA_OneTime_Experiment
  rw [wp_bind]
  refine congrArg (wp _) (funext fun ⟨pk, sk⟩ => ?_)
  simp only [IND_CPA_cutAdversary, wp_bind, bind_assoc, pure_bind]
  rw [← wpFold_implSpec]
  exact congrArg (PFunctor.FreeM.wpFold _ _) (funext fun cursor =>
    wp_encrypt_headChallenge_afterChallenge pk b post cursor.residual)

/-- One-time to multi-query lift with the step adversaries defined by cuts. -/
theorem IND_CPA_Advantage_le_sum_oneTime_cutAdversary [Inhabited M]
    (adversary : encAlg'.IND_CPA_Adversary) (q : ℕ)
    (hq : adversary.MakesAtMostQueries q) :
    IND_CPA_Advantage (encAlg := encAlg') adversary ≤
      ∑ k ∈ Finset.range q, IND_CPA_OneTime_Advantage encAlg' ProbCompRuntime.probComp
        (IND_CPA_cutAdversary (encAlg' := encAlg') adversary k) :=
  IND_CPA_Advantage_le_sum_oneTime_of_cutValue adversary q hq _ fun k b =>
    wp_IND_CPA_OneTime_Experiment_cutAdversary adversary k b _

end AsymmEncAlg

/-! ## Checks -/

example : type_of% @AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_stepAdversary :=
  @AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_stepAdversary_of_cuts

#print axioms OracleComp.ProgramLogic.wp_simulateQ_add_sum_cutValue
#print axioms AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_stepAdversary_of_cuts
#print axioms AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_cutAdversary
