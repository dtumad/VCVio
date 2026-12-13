/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import PolyFun.PFunctor.Free.Measure.Fork
public import ToMathlib.Data.ENNReal.SumSquares
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.Structures
public import VCVio.ProgramLogic.Unary.HoareTriple

import VCVio.OracleComp.EvalDist.Measure

/-!
# Replay-Based Forking

`contextFork main qb i cf` runs `main` once. The output `x` selects, through `cf`, the index `s`
of a query with input `i`. The fork then runs what is left before that query once more, and
succeeds when the two runs receive different answers to that query and the second output
selects `s` as well.

The fork is PolyFun's `PFunctor.FreeM.forkBy` at the stopping rules
`PFunctor.FreeM.Cursor.atCall i s`. The shared prefix and the two runs are a
`PFunctor.FreeM.Path.Forked main`. `le_prEvent_isSome_contextFork` is PolyFun's
`PFunctor.FreeM.forking_bound` read through `Pr`, followed by the Cauchy--Schwarz inequality for
a finite sum.

The accompanying `QueryLog` view is an erasure interface for applications such as Fiat--Shamir
that state postconditions over transcripts: `contextFork_success` describes a successful fork by
the two logs, which share a prefix and continue with two different answers to `i`.

## Main definitions

* `replayFirstRun`: the first run of the main computation, instrumented with a query log.
* `replayFirstPath`: the intrinsic execution path taken by that first run.
* `CfReachable` / `PathCfReachable`: every selected index is a query of the run.
* `contextForkPaths`: the fork, returning the selected index and the two paths.
* `contextFork`: the fork, returning the two outputs on success.

## Main results

* `prEvent_eq_wpFold_lintegral`: an event probability is the integral fold of its indicator.
* `contextFork_success`: the two logs of a successful fork.
* `contextFork_propertyTransfer`: postconditions of the main computation transfer to both
  branches.
* `sum_sq_prEvent_le_contextFork`: the additive forking bound.
* `le_prEvent_isSome_contextFork`: the replay forking bound, stated with `Pr{…}` events of the
  output measures.

## References

* M. Bellare and G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General
  Forking Lemma*, CCS 2006. The seed-based presentation is mechanized in
  `VCVio.CryptoFoundations.SeededFork`.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal Function Finset

open scoped OracleSpec.PrimitiveQuery
open scoped PFunctor

attribute [local implicit_reducible] PFunctor.Idx

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {α : Type}

/-- Run `main` with query logging. This is the first-run object for replay forks. -/
@[reducible]
def replayFirstRun (main : OracleComp spec α) : OracleComp spec (α × QueryLog spec) :=
  main.withQueryLog

/-- The first run represented intrinsically: executing `main` returns the
typed root-to-leaf path selected by its oracle answers. -/
def replayFirstPath (main : OracleComp spec α) : OracleComp spec (PFunctor.FreeM.Path main) :=
  PFunctor.FreeM.withPath main

/-- Forget an intrinsic first-run path into the output/transcript pair used by
the probability-facing replay API. -/
def replayPathResult (main : OracleComp spec α) (path : PFunctor.FreeM.Path main) :
    α × QueryLog spec :=
  pathLogResult main path

/-- The intrinsic first-run path of a query-bind: query `t`, then for each answer `u`
prepend that answer to the path taken by the continuation `next u`. -/
@[simp] theorem replayFirstPath_query_bind (t : spec.Domain)
    (next : spec.Range t → OracleComp spec α) :
    replayFirstPath (liftM (query t) >>= next) =
      OracleComp.queryBind t fun u => PFunctor.FreeM.map
          (fun path : PFunctor.FreeM.Path (next u) =>
            (⟨u, path⟩ : PFunctor.FreeM.Path (OracleComp.queryBind t next)))
          (replayFirstPath (next u)) :=
  rfl

/-- Intrinsic path execution and writer-style query logging are the same first
run after erasing the path to its output and trace. This is the bridge that
lets replay proofs use typed paths without changing their probability API. -/
theorem map_replayPathResult_replayFirstPath (main : OracleComp spec α) :
    PFunctor.FreeM.map (replayPathResult main) (replayFirstPath main) = replayFirstRun main :=
  map_pathLogResult_withPath main

/-- A supported intrinsic path erases to a supported legacy first-run result. -/
lemma replayPathResult_mem_support_replayFirstRun
    (main : OracleComp spec α) (path : PFunctor.FreeM.Path main)
    (hpath : path ∈ support (replayFirstPath main)) :
    replayPathResult main path ∈ support (replayFirstRun main) := by
  rw [← map_replayPathResult_replayFirstPath]
  exact (support_map (replayPathResult main) (replayFirstPath main)).symm ▸
    Set.mem_image_of_mem _ hpath

/-- Every well-typed path through an oracle computation is supported. Oracle
queries have universal symbolic support, so a `Path` already contains all the
evidence needed to select its successive branches. -/
lemma mem_support_replayFirstPath (main : OracleComp spec α) (path : PFunctor.FreeM.Path main) :
    path ∈ support (replayFirstPath main) := by
  induction main with
  | pure x =>
      cases path
      change PUnit.unit ∈ support (pure PUnit.unit : OracleComp spec PUnit)
      simp
  | queryBind t next ih =>
      rcases path with ⟨answer, tail⟩
      change (⟨answer, tail⟩ : PFunctor.FreeM.Path (OracleComp.queryBind t next)) ∈
        support ((spec.query t : OracleComp spec _) >>= fun u =>
          (((fun inner : PFunctor.FreeM.Path (next u) =>
              (⟨u, inner⟩ : PFunctor.FreeM.Path (OracleComp.queryBind t next))) <$>
            replayFirstPath (next u)) : OracleComp spec _))
      rw [mem_support_bind_iff]
      refine ⟨answer, by simp, ?_⟩
      rw [support_map]
      exact Set.mem_image_of_mem _ (ih answer tail)

/-- Forgetting the path produced by the intrinsic first run recovers the
original oracle computation. -/
@[simp] theorem map_output_replayFirstPath (main : OracleComp spec α) :
    PFunctor.FreeM.output main <$> replayFirstPath main = main :=
  PFunctor.FreeM.map_output_withPath main

section quantitative

/-- Reachability hypothesis on the fork-index selector `cf`: whenever the first run
of `main` outputs `x` and the recorded log is `log`, every selected fork index
`s = cf x` actually corresponds to an `i`-query in `log` (i.e. the `s`-th
`i`-query exists in the log). In Fiat--Shamir applications `cf` extracts the
index of a recorded query, so this property holds by construction. -/
def CfReachable [DecidableEq ι] (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) :
    Prop :=
  ∀ {x : α} {log : QueryLog spec},
    (x, log) ∈ support (replayFirstRun main) →
    ∀ s : Fin (qb i + 1), cf x = some s →
      (QueryLog.getQueryValue? log i ↑s).isSome

/-- Path form of selector reachability: every run whose output selects `s` makes more than `s`
queries with input `i`. -/
def PathCfReachable [DecidableEq ι] (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) : Prop :=
  ∀ (path : PFunctor.FreeM.Path main) (s : Fin (qb i + 1)),
    cf (PFunctor.FreeM.output main path) = some s →
      (s : ℕ) < PFunctor.TraceList.occurrences (P := spec.toPFunctor) i
        (PFunctor.FreeM.Path.trace main path)

/-- Transcript reachability implies the path-level condition. -/
theorem CfReachable.toPathCfReachable [DecidableEq ι] {main : OracleComp spec α} {qb : ι → ℕ}
    {i : ι} {cf : α → Option (Fin (qb i + 1))} (hreach : CfReachable main qb i cf) :
    PathCfReachable main qb i cf := by
  intro path s hcf
  rw [← PFunctor.TraceList.getAt?_isSome_iff_lt_occurrences]
  have h := hreach (replayPathResult_mem_support_replayFirstRun main path
    (mem_support_replayFirstPath main path)) s (by simpa [replayPathResult] using hcf)
  rw [QueryLog.getQueryValue?_eq_getAt?] at h
  exact h

/-! ## The fork -/

/-- Run `main`, select the index `s` of a query with input `i` from the output, and run what is
left before that query once more. The result is the index and the two paths, or `none` when the
output selects no index. -/
def contextForkPaths [DecidableEq ι] (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) :
    OracleComp spec (Option (Fin (qb i + 1) × PFunctor.FreeM.Path.Forked main)) :=
  PFunctor.FreeM.forkBy main cf fun s => PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor) i s

/-- The success classifier of the fork. It returns the two outputs when the two runs receive
different answers at the forked query and the second output selects the same index. -/
def classifyFork [∀ t, DecidableEq (spec.Range t)] (main : OracleComp spec α) (qb : ι → ℕ)
    (i : ι) (cf : α → Option (Fin (qb i + 1)))
    (r : Fin (qb i + 1) × PFunctor.FreeM.Path.Forked main) : Option (α × α) :=
  if r.2.Diverges ∧ cf (PFunctor.FreeM.output main r.2.snd) = some r.1 then
    some (PFunctor.FreeM.output main r.2.fst, PFunctor.FreeM.output main r.2.snd)
  else none

/-- Canonical dynamically selected fork. The first execution selects an index through `cf`, and
what is left before the selected query is run a second time. -/
def contextFork [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)] (main : OracleComp spec α)
    (qb : ι → ℕ) (i : ι) (cf : α → Option (Fin (qb i + 1))) :
    OracleComp spec (Option (α × α)) :=
  (fun result => result.bind (classifyFork main qb i cf)) <$> contextForkPaths main qb i cf

/-- A successful fork, as two logs of `main`. The logs share a prefix with `s` queries with
input `i`, where `s` is the index both outputs select, and continue with two different answers
to `i`. -/
theorem contextFork_success [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) {x₁ x₂ : α}
    (h : some (x₁, x₂) ∈ support (contextFork main qb i cf)) :
    ∃ (s : Fin (qb i + 1)) (before : QueryLog spec) (v₁ v₂ : spec.Range i)
      (rest₁ rest₂ : QueryLog spec),
      cf x₁ = some s ∧ cf x₂ = some s ∧ v₁ ≠ v₂ ∧
      before.countQ (· = i) = s ∧
      (x₁, before ++ ⟨i, v₁⟩ :: rest₁) ∈ support (replayFirstRun main) ∧
      (x₂, before ++ ⟨i, v₂⟩ :: rest₂) ∈ support (replayFirstRun main) := by
  rw [contextFork, support_map] at h
  obtain ⟨result, hresult, hEq⟩ := h
  rcases result with _ | ⟨s, forked⟩
  · cases hEq
  have hcls : classifyFork main qb i cf (s, forked) = some (x₁, x₂) := hEq
  rw [classifyFork] at hcls
  split_ifs at hcls with hsucc
  obtain ⟨hdiv, hcf₂⟩ := hsucc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcls)
  obtain ⟨hcf₁, hcut⟩ := (PFunctor.FreeM.some_mem_support_forkBy_iff main cf
    (fun s => PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor) i s) s forked).1 hresult
  obtain ⟨a, v₁, v₂, r₁, r₂, hhead, hne, htr₁, htr₂⟩ := forked.exists_trace_eq_of_diverges hdiv
  have hstop : PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor) i s forked.1 = true := by
    have hor := PFunctor.FreeM.Path.stop_cut_or_head?_residual_cut main
      (PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor) i s) forked.fst
    rw [hcut] at hor
    exact hor.resolve_right (by rw [hhead]; exact Option.some_ne_none a)
  have ha : a = i :=
    Option.some.inj (hhead.symm.trans (PFunctor.FreeM.Cursor.head?_residual_of_atCall hstop))
  subst ha
  refine ⟨s, forked.1.trace.toList, v₁, v₂, r₁.toList, r₂.toList, hcf₁, hcf₂, hne, ?_, ?_, ?_⟩
  · rw [QueryLog.countQ_eq_occurrences]
    exact PFunctor.FreeM.Cursor.occurrences_trace_of_atCall hstop
  · have hmem := replayPathResult_mem_support_replayFirstRun main forked.fst
      (mem_support_replayFirstPath main forked.fst)
    rw [replayPathResult, pathLogResult, htr₁] at hmem
    exact hmem
  · have hmem := replayPathResult_mem_support_replayFirstRun main forked.snd
      (mem_support_replayFirstPath main forked.snd)
    rw [replayPathResult, pathLogResult, htr₂] at hmem
    exact hmem

/-- Transfer first-run log invariants through a successful contextual fork.
The two logs differ at the selected query. -/
theorem contextFork_propertyTransfer [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1)))
    (P_out : α → QueryLog spec → Prop)
    (hP : ∀ {x log}, (x, log) ∈ support (replayFirstRun main) → P_out x log)
    {x₁ x₂ : α} (h : some (x₁, x₂) ∈ support (contextFork main qb i cf)) :
    ∃ (log₁ log₂ : QueryLog spec) (s : Fin (qb i + 1)),
      cf x₁ = some s ∧ cf x₂ = some s ∧
      P_out x₁ log₁ ∧ P_out x₂ log₂ ∧
      QueryLog.getQueryValue? log₁ i s ≠
        QueryLog.getQueryValue? log₂ i s := by
  obtain ⟨s, before, v₁, v₂, rest₁, rest₂, hcf₁, hcf₂, hne, hcount, h₁, h₂⟩ :=
    contextFork_success main qb i cf h
  refine ⟨_, _, s, hcf₁, hcf₂, hP h₁, hP h₂, ?_⟩
  rw [← hcount, QueryLog.getQueryValue?_append_self_at_countQ,
    QueryLog.getQueryValue?_append_self_at_countQ]
  exact fun heq => hne (Option.some.inj heq)

section eventBounds

/-- The probability of an event is the fold of the integration spec at its indicator. -/
theorem prEvent_eq_wpFold_lintegral [OracleSpec.AnswerMeasure spec] {β : Type}
    (oa : OracleComp spec β) (p : β → Prop) [DecidablePred p] :
    Pr{let x ← oa}[p x] =
      PFunctor.FreeM.wpFold
        (@PFunctor.OpSpec.lintegral spec.toPFunctor (fun _ => ⊤)
          OracleSpec.AnswerMeasure.toMeasure)
        oa (fun x => if p x then 1 else 0) := by
  rw [ProgramLogic.prEvent_eq_wp_indicator, ProgramLogic.wp_eq_wpFold]

/-- A uniform answer measure on a finite type gives each answer the inverse cardinality. -/
theorem _root_.OracleSpec.AnswerMeasure.IsUniformAt.toMeasure_singleton
    [OracleSpec.AnswerMeasure spec] (i : ι)
    [OracleSpec.AnswerMeasure.IsUniformAt spec i] [Fintype (spec.Range i)] (b : spec.Range i) :
    OracleSpec.AnswerMeasure.toMeasure (spec := spec) i {b} =
      (Fintype.card (spec.Range i) : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (spec.Range i) := ⊤
  have : Nonempty (spec.Range i) := ⟨b⟩
  rw [OracleSpec.AnswerMeasure.IsUniformAt.toMeasure_eq_uniformOn,
    ProbabilityTheory.uniformOn_univ_apply_singleton]

/-- **The additive forking bound.** If every run whose output selects `s` makes more than `s`
queries with input `i`, then the sum over `s` of the squared probability that the output selects
`s` is at most the probability that the fork succeeds plus the probability that the output
selects an index, divided by the number of answers. -/
theorem sum_sq_prEvent_le_contextFork [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    [OracleSpec.AnswerMeasure.IsUniformAt spec i] [Fintype (spec.Range i)]
    (cf : α → Option (Fin (qb i + 1)))
    (hreach : PathCfReachable main qb i cf) :
    ∑ s, Pr{let x ← main}[cf x = some s] ^ 2 ≤
      Pr{let r ← contextFork main qb i cf}[r.isSome] +
        (Fintype.card (spec.Range i) : ℝ≥0∞)⁻¹ * ∑ s, Pr{let x ← main}[cf x = some s] := by
  let : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ => ⊤
  have : ∀ a, DiscreteMeasurableSpace (spec.toPFunctor.B a) := fun _ => ⟨fun _ => trivial⟩
  have key := PFunctor.FreeM.forking_bound (P := spec.toPFunctor)
    (fun a => OracleSpec.AnswerMeasure.toMeasure (spec := spec) a) main cf
    (fun s => PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor) i s)
    (c := (Fintype.card (spec.Range i) : ℝ≥0∞)⁻¹)
    (fun s cursor hstop a ha b => by
      rw [PFunctor.FreeM.Cursor.head?_residual_of_atCall hstop] at ha
      cases ha
      exact (OracleSpec.AnswerMeasure.IsUniformAt.toMeasure_singleton i b).le)
    (fun s path hs =>
      (PFunctor.FreeM.Path.head?_residual_cut_atCall_ne_none_iff i s main path).2
        (hreach path s hs))
  have hmain : ∀ s : Fin (qb i + 1), Pr{let x ← main}[cf x = some s] =
      PFunctor.FreeM.wpFold
        (PFunctor.OpSpec.lintegral fun a => OracleSpec.AnswerMeasure.toMeasure (spec := spec) a)
        main (fun x => if cf x = some s then 1 else 0) :=
    fun s => prEvent_eq_wpFold_lintegral main fun x => cf x = some s
  have hfork : Pr{let r ← contextFork main qb i cf}[r.isSome] =
      PFunctor.FreeM.wpFold
        (PFunctor.OpSpec.lintegral fun a => OracleSpec.AnswerMeasure.toMeasure (spec := spec) a)
        (PFunctor.FreeM.forkBy main cf fun s =>
          PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor) i s)
        (fun result => result.elim 0 fun r =>
          Set.indicator {forked : PFunctor.FreeM.Path.Forked main |
            forked.Diverges ∧ cf (PFunctor.FreeM.output main forked.snd) = some r.1}
            1 r.2) := by
    rw [contextFork, prEvent_map, prEvent_eq_wpFold_lintegral]
    refine congrArg _ (funext fun result => ?_)
    cases result with
    | none => rfl
    | some r =>
      by_cases h : r.2.Diverges ∧ cf (PFunctor.FreeM.output main r.2.snd) = some r.1
      · simp [classifyFork, h]
      · simp [classifyFork, h]
  simp only [hmain, hfork]
  exact key

/-- Direct probability bound for the canonical context fork. With `acc` the probability that the
output selects an index, `q` the number of indices and `h` the number of answers, the fork
succeeds with probability at least `acc * (acc / q - 1 / h)`. -/
theorem le_prEvent_isSome_contextFork [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    [OracleSpec.AnswerMeasure.IsUniformAt spec i] [Fintype (spec.Range i)]
    (cf : α → Option (Fin (qb i + 1)))
    (hreach : PathCfReachable main qb i cf) :
    (let acc : ℝ≥0∞ := ∑ s, Pr{let x ← main}[cf x = some s]
     let h : ℝ≥0∞ := Fintype.card (spec.Range i)
     let q := qb i + 1
     acc * (acc / q - h⁻¹)) ≤ Pr{let r ← contextFork main qb i cf}[r.isSome] := by
  dsimp only
  set ps : Fin (qb i + 1) → ℝ≥0∞ := fun s => Pr{let x ← main}[cf x = some s]
  set h : ℝ≥0∞ := ↑(Fintype.card (spec.Range i))
  have hsum : (∑ s, ps s) ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top (sum_prEvent_eq_some_le_one main cf)
  have hcs : (∑ s, ps s) * ((∑ s, ps s) / ((qb i + 1 : ℕ) : ℝ≥0∞)) ≤ ∑ s, ps s ^ 2 := by
    have := ENNReal.sq_sum_div_card_le_sum_sq Finset.univ ps
    rwa [Finset.card_univ, Fintype.card_fin, sq, mul_div_assoc] at this
  calc (∑ s, ps s) * ((∑ s, ps s) / ((qb i + 1 : ℕ) : ℝ≥0∞) - h⁻¹)
      = (∑ s, ps s) * ((∑ s, ps s) / ((qb i + 1 : ℕ) : ℝ≥0∞)) - (∑ s, ps s) * h⁻¹ :=
        ENNReal.mul_sub fun _ _ => hsum
    _ ≤ ∑ s, ps s ^ 2 - h⁻¹ * ∑ s, ps s := by
        rw [mul_comm (∑ s, ps s) h⁻¹]
        exact tsub_le_tsub_right hcs _
    _ ≤ _ := tsub_le_iff_right.2 (sum_sq_prEvent_le_contextFork main qb i cf hreach)

end eventBounds

end quantitative

end OracleComp
