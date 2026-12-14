import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.GenericLift
import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.CutLift

/-!
# Port (spike): the per-query IND-CPA hybrid, from cuts of the adversary's program

Two handlers that answer the queries outside a set `charged` alike are two specifications of one
computation that agree off `charged`. `OracleComp.ProgramLogic.wp_simulateQ_add_sum_cutValue`
compares them one charged call at a time: summand `k` cuts the computation before charged call `k`,
answers the queries before the cut by the first handler and the queries after the call by the
second (`OracleComp.ProgramLogic.cutValue`). The lift for any family of step adversaries whose
experiments are these cuts is `AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_of_cutValue`.

For IND-CPA the two handlers are the left and the right challenge oracle. The cut before challenge
query `k` with that query answered right is hybrid `k`, and with it answered left is hybrid
`k + 1`. The fixed-branch one-time experiment of `AsymmEncAlg.IND_CPA_stepAdversary` is such a cut,
so the one-time-to-many-time lift follows with no hybrid oracle that counts queries in a state.
-/

open MeasureTheory OracleSpec OracleComp ENNReal

namespace AsymmEncAlg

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
