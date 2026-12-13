import VCVio.OracleComp.QueryTracking.Birthday
import VCVio.CryptoFoundations.ReplayFork
import PolyFun.PFunctor.Free.Measure.Positions

/-!
# Port (spike): the birthday bound for the query log, from the union bound over positions

`OracleComp.prEvent_logCollision_le_birthday_total_tight` states that the log of a program with at
most `n` queries has a collision with probability at most `choose n 2 / |Range default|`. Here it
follows from `PFunctor.FreeM.wpFold_lintegral_withPath_le_sum_range`: the log is the trace of the
cursor at the end of the run, and after `i` answers without a collision the next answer creates
one with probability at most `i / |Range default|`.
-/

open OracleSpec OracleComp ENNReal

namespace OracleComp

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

open Classical in
/-- In a log without a collision, at most `log.length` answers to a further query create one: such
an answer equals the answer of an earlier entry. -/
theorem card_filter_logHasCollision_append_le [∀ t, Fintype (spec.Range t)]
    (log : QueryLog spec) (hlog : ¬ LogHasCollision log) (t : ι) :
    (Finset.univ.filter fun u : spec.Range t =>
      LogHasCollision (log ++ [⟨t, u⟩])).card ≤ log.length := by
  have hsub : (Finset.univ.filter fun u : spec.Range t => LogHasCollision (log ++ [⟨t, u⟩])) ⊆
      log.toFinset.biUnion fun e => Finset.univ.filter fun u : spec.Range t => HEq e.2 u := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨i, j, hij, hne, heq⟩ := hu.2
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have key : ∀ k : Fin (log ++ [(⟨t, u⟩ : (t : ι) × spec.Range t)]).length,
        (∃ h : k.val < log.length, (log ++ [⟨t, u⟩])[k] = log[k.val]) ∨
          (k.val = log.length ∧ (log ++ [⟨t, u⟩])[k] = ⟨t, u⟩) := by
      intro k
      by_cases h : k.val < log.length
      · exact Or.inl ⟨h, List.getElem_append_left h⟩
      · have hk : k.val = log.length := by
          have := k.isLt
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          omega
        exact Or.inr ⟨hk, by simp [hk]⟩
    rcases key i with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;> rcases key j with ⟨hj, hj'⟩ | ⟨hj, hj'⟩
    · rw [hi', hj'] at hne heq
      exact absurd ⟨⟨i, hi⟩, ⟨j, hj⟩, fun h => hij (Fin.ext (Fin.mk.inj h)), hne, heq⟩ hlog
    · rw [hi', hj'] at heq
      exact ⟨log[i.val], List.getElem_mem hi, heq⟩
    · rw [hi', hj'] at heq
      exact ⟨log[j.val], List.getElem_mem hj, heq.symm⟩
    · exact absurd (Fin.ext (hi.trans hj.symm)) hij
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun e _ => Finset.card_le_one.2 ?_).trans ?_
  · intro u hu u' hu'
    rw [Finset.mem_filter] at hu hu'
    exact eq_of_heq (hu.2.symm.trans hu'.2)
  · simpa using List.toFinset_card_le log

/-- **Birthday bound for the log**, from the union bound over the positions of a run. -/
theorem prEvent_logCollision_le_choose_two_div [UniformAnswerMeasure spec]
    [∀ t, Fintype (spec.Range t)] {α : Type} [Inhabited ι] (oa : OracleComp spec α) (n : ℕ)
    (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[LogHasCollision z.2] ≤
      (Nat.choose n 2 : ℝ≥0∞) / (Fintype.card (spec.Range default)) := by
  classical
  let : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ => ⊤
  have : ∀ a, DiscreteMeasurableSpace (spec.toPFunctor.B a) := fun _ => ⟨fun _ => trivial⟩
  have hpr : Pr{let z ← (simulateQ loggingOracle oa).run}[LogHasCollision z.2] =
      PFunctor.FreeM.wpFold
        (PFunctor.OpSpec.lintegral fun a => OracleSpec.AnswerMeasure.toMeasure (spec := spec) a)
        (PFunctor.FreeM.withPath oa)
        (fun path => if LogHasCollision (spec := spec) (PFunctor.FreeM.Path.trace oa path).toList
          then 1 else 0) := by
    rw [show (simulateQ loggingOracle oa).run = oa.withQueryLog from rfl,
      ← map_pathLogResult_withPath]
    change Pr{let z ← pathLogResult oa <$>
      (PFunctor.FreeM.withPath oa : OracleComp spec _)}[LogHasCollision z.2] = _
    rw [prEvent_map, prEvent_eq_wpFold_lintegral]
  rw [hpr, div_eq_mul_inv, ← PFunctor.FreeM.sum_range_natCast_mul_eq_choose_two_mul]
  have key := PFunctor.FreeM.wpFold_lintegral_withPath_le_sum_range (P := spec.toPFunctor)
    (fun a => OracleSpec.AnswerMeasure.toMeasure (spec := spec) a) oa
    (fun cursor => decide (LogHasCollision (spec := spec) cursor.trace.toList))
    (fun i => (i : ℝ≥0∞) * (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹) (q := n) hbound
    (decide_eq_false fun ⟨i, _⟩ => i.elim0)
    (fun a next spine hspine => ?_)
  · simpa [PFunctor.FreeM.Cursor.trace_ofPath] using key
  · have hlog : ¬ LogHasCollision (spec := spec) spine.trace.toList := of_decide_eq_false hspine
    have hint : ∫⁻ b, (if decide (LogHasCollision (spec := spec) (spine.snoc b).trace.toList) =
          true then 1 else 0) ∂(OracleSpec.AnswerMeasure.toMeasure (spec := spec) a) =
        Pr{let u ← (liftM (OracleSpec.query a) : OracleComp spec (spec.Range a))}[
          LogHasCollision (spec := spec) (spine.trace.toList ++ [⟨a, u⟩])] := by
      rw [prEvent_eq_wpFold_lintegral]
      change ∫⁻ b, _ ∂_ = ∫⁻ b, _ ∂_
      refine MeasureTheory.lintegral_congr fun b => ?_
      simp only [PFunctor.FreeM.Cursor.Spine.trace_snoc, FreeMonoid.toList_mul,
        decide_eq_true_eq]
      rfl
    rw [hint, prEvent_liftM_query_eq_card_div, div_eq_mul_inv]
    gcongr
    · exact_mod_cast (card_filter_logHasCollision_append_le _ hlog a).trans
        (PFunctor.FreeM.Cursor.Spine.length_eq_length_trace spine).ge
    · exact_mod_cast hrange a

end OracleComp

example : type_of% @OracleComp.prEvent_logCollision_le_birthday_total_tight :=
  @OracleComp.prEvent_logCollision_le_choose_two_div

#print axioms OracleComp.prEvent_logCollision_le_choose_two_div
