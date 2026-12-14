/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Unary.HoareTriple
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import PolyFun.PFunctor.Free.Cursor.Subst

/-!
# The value of a computation cut before a query

`OracleComp.ProgramLogic.cutValue impl₀ impl impl₁ charged k oa post` is the expected value of
`post` when `oa` is cut before call `k` of the queries in `charged`: the queries before the cut
are answered by the handler `impl₀`, the query at the cut by `impl`, and the queries after it by
`impl₁`. It is `PFunctor.FreeM.wpFoldCut` at the specifications of the three handlers.

Two handlers that answer the queries outside `charged` alike differ by a sum of such values
(`OracleComp.ProgramLogic.wp_simulateQ_add_sum_cutValue`), so the cuts are the hybrids between the
two handlers, with no counter in a state.

A cut of a sequence falls in its first part or after it
(`OracleComp.ProgramLogic.cutValue_bind_of_lt`, `OracleComp.ProgramLogic.cutValue_bind_of_le`).
For a computation run through a stateful handler this gives the cut one source query at a time
(`OracleComp.ProgramLogic.cutValue_run_simulateQ_query_bind_of_lt`,
`OracleComp.ProgramLogic.cutValue_run_simulateQ_query_bind_of_le`), and
`OracleComp.ProgramLogic.cutValue_run_simulateQ` is the same as one fold over the source
computation.

`OracleComp.cutAt` is the cut as a computation, which returns the computation that is left.
What is left is an output or starts with a charged query
(`OracleComp.eq_pure_or_query_bind_of_mem_support_cutAt`), and neither the cut nor what is left
makes more queries than the computation (`OracleComp.isQueryBoundP_cutAt`,
`OracleComp.isQueryBoundP_of_mem_support_cutAt`). `OracleComp.cutAt_run_simulateQ` is the cut of a
computation run through a stateful handler, and
`OracleComp.ProgramLogic.cutValue_run_simulateQ_eq_wp_cutAt` reads the value of that cut from the
source computation cut as a computation.
-/

public section

open MeasureTheory OracleSpec OracleComp ENNReal

namespace OracleComp

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}

/-! ## Computations that make a fixed number of queries -/

/-- Every run of `oa` makes exactly `n` of the queries in `p`. -/
abbrev CallsExactlyP (oa : OracleComp spec α) (p : ι → Prop) (n : ℕ) : Prop :=
  PFunctor.FreeM.CallsExactly (P := spec.toPFunctor) p oa n

theorem callsExactlyP_pure (p : ι → Prop) (a : α) :
    (pure a : OracleComp spec α).CallsExactlyP p 0 :=
  .pure a

theorem callsExactlyP_query_bind_of_pos {p : ι → Prop} {t : ι} (ht : p t)
    {oa : spec.Range t → OracleComp spec α} {n : ℕ} (h : ∀ u, (oa u).CallsExactlyP p n) :
    (liftM (spec.query t) >>= oa).CallsExactlyP p (n + 1) :=
  .charged ht h

theorem callsExactlyP_query_bind_of_not {p : ι → Prop} {t : ι} (ht : ¬ p t)
    {oa : spec.Range t → OracleComp spec α} {n : ℕ} (h : ∀ u, (oa u).CallsExactlyP p n) :
    (liftM (spec.query t) >>= oa).CallsExactlyP p n :=
  .other ht h

/-! ## A computation cut before a query -/

/-- The computation cut before call `k` of the queries in `p`: it runs `oa` up to that query and
returns the computation that is left, which starts with that query. A run that ends before the
cut returns its output as a computation. -/
@[expose] def cutAt (p : ι → Prop) [DecidablePred p] (k : ℕ) (oa : OracleComp spec α) :
    OracleComp spec (OracleComp spec α) :=
  PFunctor.FreeM.cutAt (P := spec.toPFunctor) p k oa

@[simp]
theorem cutAt_pure (p : ι → Prop) [DecidablePred p] (k : ℕ) (a : α) :
    cutAt p k (pure a : OracleComp spec α) = pure (pure a) :=
  rfl

/-- A cut before call `0` at a query in `p` returns the computation. -/
theorem cutAt_query_bind_zero {p : ι → Prop} [DecidablePred p] {t : ι} (ht : p t)
    (oa : spec.Range t → OracleComp spec α) :
    cutAt p 0 (liftM (spec.query t) >>= oa) = pure (liftM (spec.query t) >>= oa) :=
  PFunctor.FreeM.cutAt_liftBind_zero (P := spec.toPFunctor) ht oa

/-- A cut before call `k + 1` passes a query in `p` and cuts what is left before call `k`. -/
theorem cutAt_query_bind_succ {p : ι → Prop} [DecidablePred p] {t : ι} (ht : p t) (k : ℕ)
    (oa : spec.Range t → OracleComp spec α) :
    cutAt p (k + 1) (liftM (spec.query t) >>= oa) =
      liftM (spec.query t) >>= fun u => cutAt p k (oa u) :=
  PFunctor.FreeM.cutAt_liftBind_succ (P := spec.toPFunctor) ht k oa

/-- A cut passes a query outside `p` and keeps its index. -/
theorem cutAt_query_bind_of_not {p : ι → Prop} [DecidablePred p] {t : ι} (ht : ¬ p t) (k : ℕ)
    (oa : spec.Range t → OracleComp spec α) :
    cutAt p k (liftM (spec.query t) >>= oa) =
      liftM (spec.query t) >>= fun u => cutAt p k (oa u) :=
  PFunctor.FreeM.cutAt_liftBind_of_not (P := spec.toPFunctor) ht k oa

/-- A computation cut, followed by what is left, is the computation. -/
theorem cutAt_bind_id (p : ι → Prop) [DecidablePred p] (k : ℕ) (oa : OracleComp spec α) :
    cutAt p k oa >>= id = oa :=
  PFunctor.FreeM.cutAt_bind_id (P := spec.toPFunctor) p k oa

/-- What a cut leaves is an output or starts with a query in `p`. -/
theorem eq_pure_or_query_bind_of_mem_support_cutAt {p : ι → Prop} [DecidablePred p] {k : ℕ}
    {oa rest : OracleComp spec α} (h : rest ∈ support (cutAt p k oa)) :
    (∃ a, rest = pure a) ∨
      ∃ t, p t ∧ ∃ ob : spec.Range t → OracleComp spec α, rest = liftM (spec.query t) >>= ob := by
  induction oa using OracleComp.inductionOn generalizing k with
  | pure a =>
      rw [cutAt_pure, mem_support_pure_iff] at h
      exact Or.inl ⟨a, h⟩
  | query_bind t ob ih =>
      by_cases ht : p t
      · cases k with
        | zero =>
            rw [cutAt_query_bind_zero ht, mem_support_pure_iff] at h
            exact Or.inr ⟨t, ht, ob, h⟩
        | succ k =>
            rw [cutAt_query_bind_succ ht, mem_support_bind_iff] at h
            obtain ⟨u, _, hu⟩ := h
            exact ih u hu
      · rw [cutAt_query_bind_of_not ht, mem_support_bind_iff] at h
        obtain ⟨u, _, hu⟩ := h
        exact ih u hu

/-- A cut makes no more queries of a kind than the computation it cuts. -/
theorem isQueryBoundP_cutAt {p' : ι → Prop} [DecidablePred p'] {oa : OracleComp spec α} {n : ℕ}
    (h : IsQueryBoundP oa p' n) (p : ι → Prop) [DecidablePred p] (k : ℕ) :
    IsQueryBoundP (cutAt p k oa) p' n := by
  induction oa using OracleComp.inductionOn generalizing k n with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t ob ih =>
      by_cases ht : p t
      · cases k with
        | zero =>
            rw [cutAt_query_bind_zero ht]
            exact isQueryBoundP_pure _ _ _
        | succ k =>
            rw [cutAt_query_bind_succ ht]
            rw [isQueryBoundP_query_bind_iff] at h ⊢
            exact ⟨h.1, fun u => ih u (h.2 u) k⟩
      · rw [cutAt_query_bind_of_not ht]
        rw [isQueryBoundP_query_bind_iff] at h ⊢
        exact ⟨h.1, fun u => ih u (h.2 u) k⟩

/-- A cut before call `k` of the queries in `p` makes at most `k` of them. -/
theorem isQueryBoundP_cutAt_self (p : ι → Prop) [DecidablePred p] (k : ℕ)
    (oa : OracleComp spec α) : IsQueryBoundP (cutAt p k oa) p k := by
  induction oa using OracleComp.inductionOn generalizing k with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t ob ih =>
      by_cases ht : p t
      · cases k with
        | zero =>
            rw [cutAt_query_bind_zero ht]
            exact isQueryBoundP_pure _ _ _
        | succ k =>
            rw [cutAt_query_bind_succ ht, isQueryBoundP_query_bind_iff]
            refine ⟨Or.inr (Nat.succ_pos k), fun u => ?_⟩
            rw [ite_eq_left ht]
            exact ih u k
      · rw [cutAt_query_bind_of_not ht, isQueryBoundP_query_bind_iff]
        refine ⟨Or.inl ht, fun u => ?_⟩
        rw [ite_eq_right ht]
        exact ih u k

/-- What a cut leaves makes no more queries of a kind than the computation it cuts. -/
theorem isQueryBoundP_of_mem_support_cutAt {p' : ι → Prop} [DecidablePred p']
    {oa rest : OracleComp spec α} {n : ℕ} (h : IsQueryBoundP oa p' n) {p : ι → Prop}
    [DecidablePred p] {k : ℕ} (hr : rest ∈ support (cutAt p k oa)) :
    IsQueryBoundP rest p' n := by
  induction oa using OracleComp.inductionOn generalizing k n with
  | pure a =>
      rw [cutAt_pure, mem_support_pure_iff] at hr
      subst hr
      exact isQueryBoundP_pure _ _ _
  | query_bind t ob ih =>
      have hstep : ∀ k, (∃ u, rest ∈ support (cutAt p k (ob u))) →
          IsQueryBoundP rest p' n := by
        rintro k ⟨u, hu⟩
        rw [isQueryBoundP_query_bind_iff] at h
        exact (ih u (h.2 u) hu).mono (by split <;> omega)
      by_cases ht : p t
      · cases k with
        | zero =>
            rw [cutAt_query_bind_zero ht, mem_support_pure_iff] at hr
            subst hr
            exact h
        | succ k =>
            rw [cutAt_query_bind_succ ht, mem_support_bind_iff] at hr
            obtain ⟨u, _, hu⟩ := hr
            exact hstep k ⟨u, hu⟩
      · rw [cutAt_query_bind_of_not ht, mem_support_bind_iff] at hr
        obtain ⟨u, _, hu⟩ := hr
        exact hstep k ⟨u, hu⟩

/-- The cut of a computation run through a stateful handler. If the handler makes one query in
`p` for each source query in `pₛ` and none for the others, from every state, the run cut before
call `k` is the run of the source computation cut before its call `k`, followed by the cut of the
run of what is left, from the state reached, before its first call. -/
theorem cutAt_run_simulateQ {ιₛ : Type} {specₛ : OracleSpec.{0, 0} ιₛ} {σ : Type}
    (handler : QueryImpl specₛ (StateT σ (OracleComp spec))) (pₛ : ιₛ → Prop)
    [DecidablePred pₛ] (p : ι → Prop) [DecidablePred p]
    (hh : ∀ t s, ((handler t).run s).CallsExactlyP p (if pₛ t then 1 else 0))
    (k : ℕ) (oa : OracleComp specₛ α) (s : σ) :
    cutAt p k ((simulateQ handler oa).run s) =
      (simulateQ handler (cutAt pₛ k oa)).run s >>= fun z =>
        cutAt p 0 ((simulateQ handler z.1).run z.2) :=
  PFunctor.FreeM.cutAt_run_liftM (P := specₛ.toPFunctor) (Q := spec.toPFunctor) handler pₛ p hh
    k oa s

namespace ProgramLogic

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} [AnswerMeasure spec']

/-! ## A handler as a specification -/

/-- A handler read as a specification of the queries it answers: a query is worth the expectation
of its continuation over the handler's answer. -/
@[expose] noncomputable def implSpec (impl : QueryImpl spec (OracleComp spec')) :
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

/-! ## The value of a computation cut before a charged query -/

/-- The value of `oa` cut before call `k` of the queries in `charged`: the queries before the cut
are answered by `impl₀`, the query at the cut by `impl`, and the queries after it by `impl₁`. A run
that ends before the cut is worth `post` of its output. -/
@[expose] noncomputable def cutValue (impl₀ impl impl₁ : QueryImpl spec (OracleComp spec'))
    (charged : ι → Prop) [DecidablePred charged] (k : ℕ) (oa : OracleComp spec α)
    (post : α → ℝ≥0∞) : ℝ≥0∞ :=
  PFunctor.FreeM.wpFoldCut (P := spec.toPFunctor) (implSpec impl₀) (implSpec impl)
    (implSpec impl₁) charged k oa post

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
  exact PFunctor.FreeM.wpFoldCut_liftBind_zero (P := spec.toPFunctor) _ _ _ ht oa post

/-- A cut before charged call `k + 1` at a charged query answers that query by `impl₀` and cuts
what is left before charged call `k`. -/
theorem cutValue_query_bind_succ {t : ι} (ht : charged t) (k : ℕ)
    (oa : spec.Range t → OracleComp spec α) (post : α → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged (k + 1) (liftM (spec.query t) >>= oa) post =
      wp (impl₀ t) fun u => cutValue impl₀ impl impl₁ charged k (oa u) post := by
  rw [← implSpec_apply]
  exact PFunctor.FreeM.wpFoldCut_liftBind_succ (P := spec.toPFunctor) _ _ _ ht k oa post

/-- A cut at a query outside `charged` answers that query by `impl₀` and cuts what is left. -/
theorem cutValue_query_bind_of_not {t : ι} (ht : ¬ charged t) (k : ℕ)
    (oa : spec.Range t → OracleComp spec α) (post : α → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged k (liftM (spec.query t) >>= oa) post =
      wp (impl₀ t) fun u => cutValue impl₀ impl impl₁ charged k (oa u) post := by
  rw [← implSpec_apply]
  exact PFunctor.FreeM.wpFoldCut_liftBind_of_not (P := spec.toPFunctor) _ _ _ ht k oa post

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
  exact PFunctor.FreeM.wpFold_add_sum_wpFoldCut (implSpec_additive impl₀)
    (implSpec impl₁) charged
    (fun t ht => funext fun k => by rw [implSpec_apply, implSpec_apply, hagree t ht]) post oa q hq

/-- The value of a cut is the expectation, over the computation cut there and answered by
`impl₀`, of the value of what is left, cut before its first charged call. -/
theorem cutValue_eq_wp_simulateQ_cutAt (k : ℕ) (oa : OracleComp spec α) (post : α → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged k oa post =
      wp (simulateQ impl₀ (cutAt charged k oa)) fun rest =>
        cutValue impl₀ impl impl₁ charged 0 rest post := by
  rw [← wpFold_implSpec]
  exact PFunctor.FreeM.wpFoldCut_eq_wpFold_cutAt (P := spec.toPFunctor) charged _ _ _ k oa post

/-- Changing the result of a computation changes the value of a cut only through `post`. -/
theorem cutValue_map {β : Type} (f : α → β) (k : ℕ) (oa : OracleComp spec α)
    (post : β → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged k (f <$> oa) post =
      cutValue impl₀ impl impl₁ charged k oa fun a => post (f a) :=
  PFunctor.FreeM.wpFoldCut_map (P := spec.toPFunctor) _ _ _ f k oa post

/-! ## The cut of a sequence -/

/-- A cut that falls after the first part of a sequence passes it: `impl₀` answers the first
part, and the cut of the second part loses the charged calls made in the first. -/
theorem cutValue_bind_of_le {β : Type} {ob : OracleComp spec β} {n : ℕ}
    (hob : ob.CallsExactlyP charged n) (f : β → OracleComp spec α) {k : ℕ} (hk : n ≤ k)
    (post : α → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged k (ob >>= f) post =
      wp (simulateQ impl₀ ob) fun b => cutValue impl₀ impl impl₁ charged (k - n) (f b) post := by
  rw [← wpFold_implSpec]
  exact PFunctor.FreeM.wpFoldCut_bind_of_le (P := spec.toPFunctor) _ _ _ hob f hk post

/-- A cut that falls inside the first part of a sequence is a cut of the first part, and `impl₁`
answers the second part. -/
theorem cutValue_bind_of_lt {β : Type} {ob : OracleComp spec β} {n : ℕ}
    (hob : ob.CallsExactlyP charged n) (f : β → OracleComp spec α) {k : ℕ} (hk : k < n)
    (post : α → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged k (ob >>= f) post =
      cutValue impl₀ impl impl₁ charged k ob fun b => wp (simulateQ impl₁ (f b)) post := by
  simp only [← wpFold_implSpec]
  exact PFunctor.FreeM.wpFoldCut_bind_of_lt (P := spec.toPFunctor) _ _ _ hob f hk post

/-! ## The cut of a computation run through a stateful handler -/

section Stateful

variable {ιₛ : Type} {specₛ : OracleSpec.{0, 0} ιₛ} {σ : Type}
  (handler : QueryImpl specₛ (StateT σ (OracleComp spec)))

/-- The run of a query followed by a continuation is the handler's computation for the query,
followed by the run of the continuation from the state it leaves. -/
theorem run_simulateQ_query_bind (t : ιₛ) (oa : specₛ.Range t → OracleComp specₛ α) (s : σ) :
    (simulateQ handler (liftM (specₛ.query t) >>= oa)).run s =
      (handler t).run s >>= fun z => (simulateQ handler (oa z.1)).run z.2 := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

/-- A source query that the handler answers without a query does not move the cut. -/
theorem cutValue_run_simulateQ_query_bind_of_pure {t : ιₛ} {s : σ} {z : specₛ.Range t × σ}
    (ht : (handler t).run s = pure z) (oa : specₛ.Range t → OracleComp specₛ α) (k : ℕ)
    (post : α × σ → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged k
        ((simulateQ handler (liftM (specₛ.query t) >>= oa)).run s) post =
      cutValue impl₀ impl impl₁ charged k ((simulateQ handler (oa z.1)).run z.2) post := by
  rw [run_simulateQ_query_bind, ht, pure_bind]

/-- A cut that falls after the handler's computation for the first source query: `impl₀` answers
that computation, and the cut of the rest loses the charged calls made in it. -/
theorem cutValue_run_simulateQ_query_bind_of_le {t : ιₛ} {s : σ} {n : ℕ}
    (ht : ((handler t).run s).CallsExactlyP charged n)
    (oa : specₛ.Range t → OracleComp specₛ α) {k : ℕ} (hk : n ≤ k) (post : α × σ → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged k
        ((simulateQ handler (liftM (specₛ.query t) >>= oa)).run s) post =
      wp (simulateQ impl₀ ((handler t).run s)) fun z =>
        cutValue impl₀ impl impl₁ charged (k - n) ((simulateQ handler (oa z.1)).run z.2) post := by
  rw [run_simulateQ_query_bind, cutValue_bind_of_le impl₀ impl impl₁ charged ht _ hk]

/-- A cut that falls inside the handler's computation for the first source query is a cut of that
computation, and `impl₁` answers the run of the rest. -/
theorem cutValue_run_simulateQ_query_bind_of_lt {t : ιₛ} {s : σ} {n : ℕ}
    (ht : ((handler t).run s).CallsExactlyP charged n)
    (oa : specₛ.Range t → OracleComp specₛ α) {k : ℕ} (hk : k < n) (post : α × σ → ℝ≥0∞) :
    cutValue impl₀ impl impl₁ charged k
        ((simulateQ handler (liftM (specₛ.query t) >>= oa)).run s) post =
      cutValue impl₀ impl impl₁ charged k ((handler t).run s) fun z =>
        wp (simulateQ impl₁ ((simulateQ handler (oa z.1)).run z.2)) post := by
  rw [run_simulateQ_query_bind, cutValue_bind_of_lt impl₀ impl impl₁ charged ht _ hk]

/-- **The cut of a computation run through a stateful handler.** If the handler makes one charged
query for each source query in `chargedₛ` and none for the others, from every state, the run cut
before charged call `k` is the source computation cut before its call `k` of `chargedₛ`. The three
handlers are read through `handler`, and the query at the cut is read by the cut of the handler's
computation for it. -/
theorem cutValue_run_simulateQ (chargedₛ : ιₛ → Prop) [DecidablePred chargedₛ]
    (hh : ∀ t s, ((handler t).run s).CallsExactlyP charged (if chargedₛ t then 1 else 0))
    (k : ℕ) (oa : OracleComp specₛ α) (post : α → σ → ℝ≥0∞) (s : σ) :
    cutValue impl₀ impl impl₁ charged k ((simulateQ handler oa).run s) (fun z => post z.1 z.2) =
      PFunctor.FreeM.wpFoldCut (P := specₛ.toPFunctor)
        ((implSpec impl₀).statePullback handler)
        (PFunctor.OpSpec.statePullbackCut (Q := spec.toPFunctor) handler (implSpec impl₀)
          (implSpec impl) (implSpec impl₁) charged)
        ((implSpec impl₁).statePullback handler) chargedₛ k oa post s :=
  PFunctor.FreeM.wpFoldCut_run_liftM (P := specₛ.toPFunctor) (Q := spec.toPFunctor) handler
    (implSpec impl₀) (implSpec impl) (implSpec impl₁) chargedₛ charged hh k oa post s

/-- The value of a cut of a run through a stateful handler, read from the source computation cut
as a computation. If the handler makes one charged query for each source query in `chargedₛ` and
none for the others, from every state, then `impl₀` answers the run of the source cut, and the run
of what is left is cut before its first charged call. -/
theorem cutValue_run_simulateQ_eq_wp_cutAt (chargedₛ : ιₛ → Prop) [DecidablePred chargedₛ]
    (hh : ∀ t s, ((handler t).run s).CallsExactlyP charged (if chargedₛ t then 1 else 0))
    (k : ℕ) (oa : OracleComp specₛ α) (post : α × σ → ℝ≥0∞) (s : σ) :
    cutValue impl₀ impl impl₁ charged k ((simulateQ handler oa).run s) post =
      wp (simulateQ impl₀ ((simulateQ handler (cutAt chargedₛ k oa)).run s)) fun z =>
        cutValue impl₀ impl impl₁ charged 0 ((simulateQ handler z.1).run z.2) post := by
  rw [cutValue_eq_wp_simulateQ_cutAt, cutAt_run_simulateQ handler chargedₛ charged hh,
    simulateQ_bind, wp_bind]
  exact congrArg (wp _) (funext fun z =>
    (cutValue_eq_wp_simulateQ_cutAt impl₀ impl impl₁ charged 0 _ post).symm)

end Stateful

end ProgramLogic

end OracleComp
