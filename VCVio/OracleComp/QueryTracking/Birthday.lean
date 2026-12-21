/-
Copyright (c) 2026 James Waters. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James Waters
-/

module
public import VCVio.OracleComp.QueryTracking.Collision
public import ToMathlib.Data.ENNReal.Gauss
public import VCVio.OracleComp.EvalDist.Measure
import PolyFun.PFunctor.Free.Measure.Positions
import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# Birthday bounds for random-oracle collisions

This file bounds the probability that a computation making at most `n` oracle queries finds a
collision: two distinct inputs with equal answers (`OracleComp.LogHasCollision`,
`OracleComp.CacheHasCollision`). Probabilities use the answer distribution
`OracleSpec.UniformAnswerMeasure spec`, which answers every query made by the computation with an
independent uniform sample from its answer type. The query bound `n` counts every query,
including repeated ones (`OracleComp.IsTotalQueryBound`).

The bounds come in two forms.

* **Log collisions.** Run `oa` with `OracleSpec.loggingOracle` and look for a collision in the log.
  Each query, even one at an input queried before, gets a fresh uniform answer. A collision needs
  two distinct inputs, and a repeated query never counts.
* **Cache collisions.** Run `oa` with `OracleSpec.cachingOracle` from the empty cache and look for
  a collision in the final cache. A repeated query returns the cached answer, which makes this run
  a lazily sampled random oracle. Only cache misses add entries, and only they can create a
  collision.

When the oracles have answer types of different sizes, the bounds use the smallest one. The
hypothesis `hrange` says that `spec.Range default` is the smallest answer type, and the bounds
divide by its cardinality `Fintype.card (spec.Range default)`, written `|Range default|` below.

## Main statements

* `OracleComp.prEvent_pair_collision_le`: two fixed positions of the log have distinct inputs and
  equal answers with probability at most `1 / |Range default|`.
* `OracleComp.prEvent_logCollision_le_birthday_total_tight`: the log has a collision with
  probability at most `choose n 2 / |Range default|`, the number of pairs of positions divided by
  the size of the answer type.
* `OracleComp.prEvent_logCollision_le_birthday_total`: the same with the bound
  `n ^ 2 / (2 * |Range default|)`.
* `OracleComp.card_responses_creating_cacheCollision_le`: in a cache without collisions, caching
  an answer at one input creates a collision for at most `S.card` answers, where the finite set
  `S` contains every populated input.
* `OracleComp.prEvent_cacheCollision_le_birthday_total_tight`: the final cache has a collision with
  probability at most `n * (n - 1) / (2 * |Range default|)`.
* `OracleComp.prEvent_cacheCollision_le_birthday_total`: the same with the bound
  `n ^ 2 / (2 * |Range default|)`.
* `OracleComp.prEvent_cacheCollision_le_birthday`: with at most `t` queries at each of the
  `Fintype.card ι` inputs, the bound `(Fintype.card ι * t) ^ 2 / (2 * |Range default|)`.

## Implementation notes

The proofs follow the textbook birthday argument. A per-pair bound says that two fixed queries
with distinct inputs have equal answers with probability at most `1 / |Range default|`, and a
union bound over the pairs gives the total. The cache bound is proved by induction on the
computation: the `j`-th cache miss creates a collision with probability at most
`j / |Range default|`, and the sum over `j < n` is `n * (n - 1) / (2 * |Range default|)`.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal Finset

open scoped OracleSpec.PrimitiveQuery

namespace OracleComp

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

section logCollision

variable [UniformAnswerMeasure spec] [∀ t, Fintype (spec.Range t)]

/-! ## Per-pair collision bound

For two positions of the log with distinct inputs, the answers are equal with probability at most
`1 / |Range default|`, because each query gets an independent uniform answer. -/

/-- A single uniform query hits a fixed sigma-typed entry with probability at most the inverse
cardinality of that entry's response type. -/
private lemma prEvent_query_mk_eq_le (t : spec.Domain)
    (entry : (t : spec.Domain) × spec.Range t) :
    Pr{let u ← (query t : OracleComp spec (spec.Range t))}[Sigma.mk t u = entry] ≤
      (Fintype.card (spec.Range entry.1) : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨t', v⟩ := entry
  by_cases ht : t = t'
  · subst ht
    rw [prEvent_liftM_query_eq_card_div]
    have hfilter : (Finset.univ.filter fun u : spec.Range t =>
        (⟨t, u⟩ : (t : spec.Domain) × spec.Range t) = ⟨t, v⟩) = {v} := by
      ext u; simp
    rw [hfilter, Finset.card_singleton, Nat.cast_one, one_div]
  · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun u h =>
      ht (congrArg Sigma.fst h)) bot_le

/-- Under uniform answers, the `k`-th entry of the log of `oa` is a fixed input-answer pair
`⟨t, v⟩` with probability at most `1 / Fintype.card (spec.Range t)`, because the answer at that
position is an independent uniform sample. -/
theorem prEvent_log_entry_eq_le {α : Type}
    (oa : OracleComp spec α)
    (k : ℕ) (entry : (t : spec.Domain) × spec.Range t) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[z.2[k]? = some entry] ≤
      (Fintype.card (spec.Range entry.1) : ℝ≥0∞)⁻¹ := by
  classical
  induction oa using OracleComp.inductionOn generalizing k with
  | pure x =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_) bot_le
    simp only [simulateQ_pure, WriterT.run_pure', List.empty_eq, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz; simp at h
  | query_bind t mx ih =>
    rw [run_simulateQ_loggingOracle_query_bind]
    cases k with
    | zero =>
      refine (prEvent_bind_le_prEvent_of_forall_eq_zero _ _
        (fun u => (⟨t, u⟩ : (t : spec.Domain) × spec.Range t) = entry) _
        fun u hu => ?_).trans (prEvent_query_mk_eq_le t entry)
      rw [prEvent_map]
      exact prEvent_eq_zero_of_forall_not _ _ fun z h => hu (by simpa using h)
    | succ k' =>
      refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
      rw [prEvent_map]
      simpa only [List.getElem?_cons_succ] using ih u k'

/-- Under uniform answers, the `k`-th entry of the log of `oa` is a fixed input-answer pair with
probability at most `1 / |Range default|`, when `spec.Range default` is the smallest answer type.
The statement is the same event as `prEvent_log_entry_eq_le`.

It follows from `prEvent_log_entry_eq_le`, which gives `1 / |Range entry.1|`, and the hypothesis
`hrange`. -/
theorem prEvent_log_output_heq_le {α : Type}
    [Inhabited ι]
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (oa : OracleComp spec α)
    (k : ℕ) (entry : (t : spec.Domain) × spec.Range t) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[z.2[k]? = some entry] ≤
      (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ :=
  (prEvent_log_entry_eq_le oa k entry).trans
    (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hrange entry.1)))

/-- Under uniform answers, the answer in the `k`-th entry of the log of `oa` equals a fixed value
`u₀ : spec.Range t₀` (compared with `HEq`) with probability at most `1 / |Range default|`, when
`spec.Range default` is the smallest answer type. Unlike `prEvent_log_entry_eq_le`, the event
does not constrain the input of the entry. -/
theorem prEvent_log_output_match_le {α : Type}
    [Inhabited ι]
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (oa : OracleComp spec α)
    (k : ℕ) (t₀ : spec.Domain) (u₀ : spec.Range t₀) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[∃ (s : spec.Domain) (v : spec.Range s),
        z.2[k]? = some (⟨s, v⟩ : (t : spec.Domain) × spec.Range t) ∧ HEq u₀ v] ≤
      (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
  classical
  induction oa using OracleComp.inductionOn generalizing k with
  | pure x =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_) bot_le
    simp only [simulateQ_pure, WriterT.run_pure', List.empty_eq, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨s, v, hlog, _⟩ := h; simp at hlog
  | query_bind t mx ih =>
    rw [run_simulateQ_loggingOracle_query_bind]
    cases k with
    | zero =>
      refine (prEvent_bind_le_prEvent_of_forall_eq_zero _ _ (fun u => HEq u₀ u) _
        fun u hu => ?_).trans ?_
      · rw [prEvent_map]
        refine prEvent_eq_zero_of_forall_not _ _ fun z ⟨s, v, hlog, hheq⟩ => hu ?_
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hlog
        cases hlog; exact hheq
      · rw [prEvent_liftM_query_eq_card_div]
        have hcard : (Finset.univ.filter fun u : spec.Range t => HEq u₀ u).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact eq_of_heq (ha.symm.trans hb)
        calc ((Finset.univ.filter fun u : spec.Range t => HEq u₀ u).card : ℝ≥0∞) /
              Fintype.card (spec.Range t)
            ≤ 1 / Fintype.card (spec.Range t) := by gcongr; exact_mod_cast hcard
          _ ≤ (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
            rw [one_div]; exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hrange t)
    | succ k' =>
      refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
      rw [prEvent_map]
      simpa only [List.getElem?_cons_succ] using ih u k'

/-- **Per-pair collision bound.** Under uniform answers, for two distinct positions `i` and `j`
below `n`, the event that the log of `oa` has entries at both positions, with distinct inputs and
equal answers (compared with `HEq`), has probability at most `1 / |Range default|`. The
hypothesis `hrange` says that `spec.Range default` is the smallest answer type. -/
theorem prEvent_pair_collision_le {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (i j : Fin n) (hij : i ≠ j) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[z.2.length > i.val ∧ z.2.length > j.val ∧
        z.2[i]?.bind (fun ei : (t : spec.Domain) × spec.Range t => z.2[j]?.map
          (fun ej : (t : spec.Domain) × spec.Range t => ei.1 ≠ ej.1 ∧ HEq ei.2 ej.2)) =
            some true] ≤
      (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
  refine le_trans (prEvent_mono _ _ _ fun z h => h.2.2) ?_
  suffices h : ∀ (β : Type) (ob : OracleComp spec β) (i j : ℕ) (_ : i ≠ j),
      Pr{let z ← (simulateQ loggingOracle ob).run}[z.2[i]?.bind
        (fun ei : (t : spec.Domain) × spec.Range t => z.2[j]?.map
          (fun ej : (t : spec.Domain) × spec.Range t => ei.1 ≠ ej.1 ∧ HEq ei.2 ej.2)) =
            some true] ≤
        (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ from
    h α oa i.val j.val (Fin.val_ne_of_ne hij)
  intro β ob
  induction ob using OracleComp.inductionOn with
  | pure x =>
    intro i j _
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_) bot_le
    simp only [simulateQ_pure, WriterT.run_pure', List.empty_eq, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz; simp at h
  | query_bind t mx ih =>
    intro i j hij
    rw [run_simulateQ_loggingOracle_query_bind]
    -- The matched output lives at position `k` in the log; both end cases reduce to
    -- `prEvent_log_output_match_le` after extracting the sigma entry.
    have key : ∀ (u : spec.Range t) (k : ℕ) (e : β × QueryLog spec → Prop),
        (∀ z, e z → ∃ s v, z.2[k]? = some ⟨s, v⟩ ∧ HEq u v) →
        Pr{let z ← (simulateQ loggingOracle (mx u)).run}[e z] ≤
          (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := fun u k e he =>
      (prEvent_mono _ _ _ he).trans (prEvent_log_output_match_le hrange (mx u) k t u)
    refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
    rw [prEvent_map]
    match i, j, hij with
    | 0, 0, hij => exact absurd rfl hij
    | 0, j' + 1, _ =>
      refine key u j' _ fun z hev => ?_
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some] at hev
      match hz : z.2[j']? with
      | none => simp [hz] at hev
      | some ⟨s, v⟩ =>
        simp only [hz, Option.map_some] at hev
        change some (t ≠ s ∧ HEq u v) = some (true = true) at hev
        have hp : t ≠ s ∧ HEq u v := (Option.some.inj hev).symm ▸ rfl
        exact ⟨s, v, rfl, hp.2⟩
    | i' + 1, 0, _ =>
      refine key u i' _ fun z hev => ?_
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at hev
      match hz : z.2[i']? with
      | none => simp [hz] at hev
      | some ⟨s, v⟩ =>
        simp only [hz, Option.bind_some, Option.map_some] at hev
        change some (s ≠ t ∧ HEq v u) = some (true = true) at hev
        have hp : s ≠ t ∧ HEq v u := (Option.some.inj hev).symm ▸ rfl
        exact ⟨s, v, rfl, hp.2.symm⟩
    | i' + 1, j' + 1, hij =>
      simpa only [List.getElem?_cons_succ] using ih u i' j' (by lia)

/-! ## Birthday bound for the log

Before the first collision a log of length `i` rules out at most `i` possible answers.
Summing the resulting bounds over positions gives the binomial coefficient. -/

omit [UniformAnswerMeasure spec] in
open Classical in
/-- In a log without a collision, at most `log.length` answers to a further query create one: such
an answer equals the answer of an earlier entry. -/
theorem card_filter_logHasCollision_append_le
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
theorem prEvent_logCollision_le_birthday_total_tight
    {α : Type} [Inhabited ι] (oa : OracleComp spec α) (n : ℕ)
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
    rw [prEvent_map, ProgramLogic.prEvent_eq_wp_indicator, ProgramLogic.wp_eq_wpFold]
  rw [hpr, div_eq_mul_inv, ← Finset.sum_range_natCast_eq_choose_two,
    Finset.sum_mul]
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
      rw [ProgramLogic.prEvent_eq_wp_indicator, ProgramLogic.wp_eq_wpFold]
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

/-- Let `oa` make at most `n` queries in total. Under uniform answers, the log of `oa` has a
collision with probability at most `n ^ 2 / (2 * |Range default|)`. This is a weaker form of
`prEvent_logCollision_le_birthday_total_tight`. -/
theorem prEvent_logCollision_le_birthday_total {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ)
    (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[LogHasCollision z.2] ≤
      (n ^ 2 : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) := by
  calc Pr{let z ← (simulateQ loggingOracle oa).run}[LogHasCollision z.2]
      ≤ (Nat.choose n 2 : ℝ≥0∞) / (Fintype.card (spec.Range default)) :=
        prEvent_logCollision_le_birthday_total_tight oa n hbound hrange
    _ ≤ (n ^ 2 : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) := by
        rw [← ENNReal.mul_div_mul_left (c := 2) (↑(Nat.choose n 2))
          (↑(Fintype.card (spec.Range default))) (by norm_num) (by norm_num)]
        gcongr
        exact_mod_cast (show 2 * Nat.choose n 2 ≤ n ^ 2 by
          rw [Nat.choose_two_right, pow_two]
          exact (Nat.mul_div_le (n * (n - 1)) 2).trans (by gcongr; lia))

end logCollision

/-! ## Cache Collisions -/

section cacheCollision

variable [DecidableEq ι]

open Classical in
/-- Let `cache₀` have no collision, and let the finite set `S` contain every input that `cache₀`
populates. Then at most `S.card` answers `u` make `cache₀.cacheQuery t u` have a collision: a
collision created by the update must pair `u` with an answer already cached at another input.

The set `S` need only contain the populated inputs; it need not be exactly the set of them. An
adaptive birthday argument can then add one input to `S` after each cache miss. -/
theorem card_responses_creating_cacheCollision_le [∀ t, Fintype (spec.Range t)]
    {cache₀ : QueryCache spec} {t : spec.Domain}
    {S : Finset spec.Domain} (hnocoll : ¬CacheHasCollision cache₀)
    (hSmem : ∀ t', cache₀ t' ≠ none → t' ∈ S) :
    (Finset.univ.filter (fun u => CacheHasCollision (cache₀.cacheQuery t u))).card ≤ S.card := by
  have hmust : ∀ u, CacheHasCollision (cache₀.cacheQuery t u) →
      ∃ t' : spec.Domain, t' ≠ t ∧ ∃ v : spec.Range t', cache₀ t' = some v ∧ HEq u v := by
    intro u ⟨t₁, t₂, u₁, u₂, hne, h1, h2, hequ⟩
    by_cases ht1 : t₁ = t
    · subst ht1
      refine ⟨t₂, hne.symm, u₂, by rwa [QueryCache.cacheQuery_of_ne _ _ hne.symm] at h2, ?_⟩
      simp only [QueryCache.cacheQuery_self, Option.some.injEq] at h1
      subst h1; exact hequ
    · by_cases ht2 : t₂ = t
      · subst ht2
        refine ⟨t₁, hne, u₁, by rwa [QueryCache.cacheQuery_of_ne _ _ ht1] at h1, ?_⟩
        simp only [QueryCache.cacheQuery_self, Option.some.injEq] at h2
        subst h2; exact hequ.symm
      · exact absurd ⟨t₁, t₂, u₁, u₂, hne, by rwa [QueryCache.cacheQuery_of_ne _ _ ht1] at h1,
          by rwa [QueryCache.cacheQuery_of_ne _ _ ht2] at h2, hequ⟩ hnocoll
  let f : spec.Range t → spec.Domain := fun u =>
    if h : CacheHasCollision (cache₀.cacheQuery t u) then (hmust u h).choose else t
  refine Finset.card_le_card_of_injOn f (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ hfeq => ?_)
  · have hu' := (Finset.mem_filter.mp hu).2
    obtain ⟨_, v, hcache, _⟩ := (hmust u hu').choose_spec
    rw [show f u = _ from dite_eq_left hu']
    exact hSmem _ (hcache ▸ Option.some_ne_none v)
  · have hu₁' := (Finset.mem_filter.mp hu₁).2
    have hu₂' := (Finset.mem_filter.mp hu₂).2
    rw [show f u₁ = _ from dite_eq_left hu₁', show f u₂ = _ from dite_eq_left hu₂'] at hfeq
    obtain ⟨_, v₁, hcache₁, heq₁⟩ := (hmust u₁ hu₁').choose_spec
    obtain ⟨_, v₂, hcache₂, heq₂⟩ := (hmust u₂ hu₂').choose_spec
    suffices aux : ∀ (a b : spec.Domain) (va : spec.Range a) (vb : spec.Range b),
        cache₀ a = some va → cache₀ b = some vb → a = b → HEq va vb from
      eq_of_heq (heq₁.trans ((aux _ _ _ _ hcache₁ hcache₂ hfeq).trans heq₂.symm))
    intro a b va vb ha hb hab
    subst hab; rw [ha] at hb; exact heq_of_eq (Option.some.inj hb)

private lemma run_simulateQ_cachingOracle_query_bind_of_hit {α : Type} {t : spec.Domain}
    {mx : spec.Range t → OracleComp spec α} {cache₀ : QueryCache spec} {v : spec.Range t}
    (hv : cache₀ t = some v) :
    (simulateQ cachingOracle (liftM (query t) >>= mx)).run cache₀ =
      (simulateQ cachingOracle (mx v)).run cache₀ := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
  have hcache : (liftM (cachingOracle t) : StateT _ (OracleComp spec) _).run cache₀ =
      pure (v, cache₀) := by
    simp [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.run_bind, StateT.run_get, hv, pure_bind, StateT.run_pure]
  rw [hcache, pure_bind]
  simp [OracleQuery.cont_query]

private lemma run_simulateQ_cachingOracle_query_bind_of_miss {α : Type} {t : spec.Domain}
    {mx : spec.Range t → OracleComp spec α} {cache₀ : QueryCache spec}
    (ht_none : cache₀ t = none) :
    (simulateQ cachingOracle (liftM (query t) >>= mx)).run cache₀ =
      liftM (query t) >>= fun u =>
        (simulateQ cachingOracle (mx u)).run (cache₀.cacheQuery t u) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
  have hstep : (liftM (cachingOracle t) : StateT _ (OracleComp spec) _).run cache₀ =
      (liftM (query t) >>= fun u => pure (u, cache₀.cacheQuery t u) : OracleComp spec _) := by
    simp only [cachingOracle.apply_eq, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.run_bind, StateT.run_get, pure_bind, ht_none]
    change (StateT.lift (PFunctor.FreeM.lift (P := spec.toPFunctor) t) cache₀ >>= _) = _
    simp only [StateT.lift, monad_norm, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, StateT.run]; rfl
  rw [hstep]; simp [monad_norm]

variable [UniformAnswerMeasure spec] [∀ t, Fintype (spec.Range t)]

/-- Run `ob`, which makes at most `m` queries, with `cachingOracle` from a cache `cache₀` that has
no collision and whose populated inputs lie in a set of at most `k` elements. Under uniform
answers, the final cache has a collision with probability at most
`∑ j ∈ range m, (k + j) / |Range default|`.

The induction generalizes over the starting cache and over `k`. A cache miss adds one input to
the set, which raises `k` to `k + 1` for the rest of the run. The hypothesis `hrange` says that
`spec.Range default` is the smallest answer type, which gives
`1 / |Range t| ≤ 1 / |Range default|` at every input `t`. The theorem
`prEvent_cacheCollision_le_birthday_total_tight` is the case `k = 0`. -/
private lemma prEvent_cacheCollision_run_le_sum_aux [Inhabited ι]
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    {β : Type} (ob : OracleComp spec β) (m k : ℕ)
    (hm : IsTotalQueryBound ob m)
    (cache₀ : QueryCache spec)
    (hnocoll : ¬CacheHasCollision cache₀)
    (hbnd : ∃ S : Finset spec.Domain, S.card ≤ k ∧ ∀ t, cache₀ t ≠ none → t ∈ S) :
    Pr{let z ← (simulateQ cachingOracle ob).run cache₀}[CacheHasCollision z.2] ≤
      ∑ j ∈ range m, ((k + j : ℕ) : ℝ≥0∞) *
        (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
  let C := (Fintype.card (spec.Range default) : ℝ≥0∞)
  induction ob using OracleComp.inductionOn generalizing m k cache₀ with
  | pure x =>
    rw [simulateQ_pure]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_) bot_le
    change z ∈ support (pure (x, cache₀) : OracleComp _ _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hnocoll h
  | query_bind t mx ih =>
    rw [isTotalQueryBound_query_bind_iff] at hm
    obtain ⟨hpos, hrest⟩ := hm
    by_cases ht : ∃ v, cache₀ t = some v
    · obtain ⟨v, hv⟩ := ht
      rw [run_simulateQ_cachingOracle_query_bind_of_hit hv]
      calc Pr{let z ← (simulateQ cachingOracle (mx v)).run cache₀}[CacheHasCollision z.2]
          ≤ ∑ j ∈ range (m - 1), ((k + j : ℕ) : ℝ≥0∞) * C⁻¹ :=
            ih v (m - 1) k (hrest v) cache₀ hnocoll hbnd
        _ ≤ ∑ j ∈ range m, ((k + j : ℕ) : ℝ≥0∞) * C⁻¹ :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le m 1))
    · push Not at ht
      have ht_none : cache₀ t = none := Option.eq_none_iff_forall_ne_some.mpr ht
      rw [run_simulateQ_cachingOracle_query_bind_of_miss ht_none]
      have hε₁ : Pr{let u ← (query t : OracleComp spec (spec.Range t))}[CacheHasCollision
          (cache₀.cacheQuery t u)] ≤ (k : ℝ≥0∞) * C⁻¹ := by
        classical
        obtain ⟨S, hScard, hSmem⟩ := hbnd
        rw [prEvent_liftM_query_eq_card_div]
        have hbad_le_k :=
          (card_responses_creating_cacheCollision_le (t := t) hnocoll hSmem).trans hScard
        calc (↑(Finset.univ.filter (fun u => CacheHasCollision (cache₀.cacheQuery t u))).card :
                ℝ≥0∞) / ↑(Fintype.card (spec.Range t))
            ≤ (k : ℝ≥0∞) / ↑(Fintype.card (spec.Range t)) :=
              ENNReal.div_le_div_right (by exact_mod_cast hbad_le_k) _
          _ ≤ (k : ℝ≥0∞) * C⁻¹ := by
              rw [ENNReal.div_eq_inv_mul, mul_comm]
              gcongr
              change (Fintype.card (spec.Range default) : ℝ≥0∞) ≤ ↑(Fintype.card (spec.Range t))
              exact_mod_cast hrange t
      have hε₂ : ∀ u ∈ support (query t : OracleComp spec (spec.Range t)),
          ¬CacheHasCollision (cache₀.cacheQuery t u) →
          Pr{let z ← (simulateQ cachingOracle (mx u)).run
                 (cache₀.cacheQuery t u)}[CacheHasCollision z.2] ≤
              ∑ j ∈ range (m - 1), ((k + 1 + j : ℕ) : ℝ≥0∞) * C⁻¹ := by
        intro u _ hnocoll'
        apply ih u (m - 1) (k + 1) (hrest u) _ hnocoll'
        obtain ⟨S, hScard, hSmem⟩ := hbnd
        exact ⟨insert t S,
          le_trans (Finset.card_insert_le t S) (by lia),
          fun t' ht' => by
            by_cases heq : t' = t
            · exact heq ▸ Finset.mem_insert_self _ S
            · rw [QueryCache.cacheQuery_of_ne cache₀ _ heq] at ht'
              exact Finset.mem_insert_of_mem (hSmem t' ht')⟩
      calc Pr{let z ← (query t : OracleComp spec (spec.Range t)) >>= fun u =>
              (simulateQ cachingOracle (mx u)).run
                (cache₀.cacheQuery t u)}[CacheHasCollision z.2]
          ≤ (k : ℝ≥0∞) * C⁻¹ + ∑ j ∈ range (m - 1), ((k + 1 + j : ℕ) : ℝ≥0∞) * C⁻¹ :=
            (prEvent_bind_le_prEvent_add_of_support _ _
              (fun u => CacheHasCollision (cache₀.cacheQuery t u)) _ hε₂).trans
              (add_le_add hε₁ le_rfl)
        _ = ∑ j ∈ range m, ((k + j : ℕ) : ℝ≥0∞) * C⁻¹ := by
            conv_rhs => rw [show m = (m - 1) + 1 from by lia]
            rw [Finset.sum_range_succ' (fun j => ((k + j : ℕ) : ℝ≥0∞) * C⁻¹)]
            simp only [Nat.add_zero]
            rw [add_comm, Finset.sum_congr rfl fun j _ => by
              rw [show k + 1 + j = k + (j + 1) from by lia]]

/-- **Birthday bound for the cache.** Let `oa` make at most `n` queries in total, counting
repeated ones, and let `spec.Range default` be the smallest answer type. Run `oa` with
`cachingOracle` from the empty cache, with uniform answers. The final cache has a collision (two
distinct inputs with equal answers) with probability at most `n * (n - 1) / (2 * |Range default|)`.
-/
theorem prEvent_cacheCollision_le_birthday_total_tight {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ)
    (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) :
    Pr{let z ← (simulateQ cachingOracle oa).run ∅}[CacheHasCollision z.2] ≤
      ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) := by
  let C := (Fintype.card (spec.Range default) : ℝ≥0∞)
  calc Pr{let z ← (simulateQ cachingOracle oa).run ∅}[CacheHasCollision z.2]
      ≤ ∑ j ∈ range n, ((0 + j : ℕ) : ℝ≥0∞) * C⁻¹ :=
        prEvent_cacheCollision_run_le_sum_aux hrange oa n 0 hbound ∅
          (by intro ⟨t₁, _, _, _, _, h1, _, _⟩; simp at h1)
          ⟨∅, by simp, fun t ht => absurd (by simp : (∅ : QueryCache spec) t = none) ht⟩
    _ = ∑ j ∈ range n, (j : ℝ≥0∞) * C⁻¹ := by simp
    _ = ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * C) := ENNReal.gauss_sum_inv_eq n C

/-- Let `oa` make at most `n` queries in total. Run with `cachingOracle` from the empty cache and
uniform answers, the final cache has a collision with probability at most
`n ^ 2 / (2 * |Range default|)`. This is a weaker form of
`prEvent_cacheCollision_le_birthday_total_tight`. -/
theorem prEvent_cacheCollision_le_birthday_total {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ)
    (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) :
    Pr{let z ← (simulateQ cachingOracle oa).run ∅}[CacheHasCollision z.2] ≤
      (n ^ 2 : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) := by
  calc Pr{let z ← (simulateQ cachingOracle oa).run ∅}[CacheHasCollision z.2]
      ≤ ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) :=
        prEvent_cacheCollision_le_birthday_total_tight oa n hbound hrange
    _ ≤ (n ^ 2 : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) := by
        gcongr; exact_mod_cast (show n * (n - 1) ≤ n ^ 2 by rw [pow_two]; gcongr; lia)

/-! ## Bounds from a per-input query bound -/

/-- Let `oa` make at most `t` queries at each input, for a finite input type `ι`. Run with
`cachingOracle` from the empty cache and uniform answers, the final cache has a collision with
probability at most `(Fintype.card ι * t) ^ 2 / (2 * |Range default|)`. The proof bounds the
total number of queries by `Fintype.card ι * t` and applies
`prEvent_cacheCollision_le_birthday_total`. -/
theorem prEvent_cacheCollision_le_birthday {α : Type} {t : ℕ}
    [Inhabited ι] [Fintype ι]
    (oa : OracleComp spec α)
    (hbound : IsPerIndexQueryBound oa (fun _ => t))
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) :
    Pr{let z ← (simulateQ cachingOracle oa).run ∅}[CacheHasCollision z.2] ≤
      ((Fintype.card ι * t) ^ 2 : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) := by
  have htotal := IsTotalQueryBound.of_perIndex hbound
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at htotal
  exact_mod_cast prEvent_cacheCollision_le_birthday_total oa _ htotal hrange

end cacheCollision

end OracleComp
