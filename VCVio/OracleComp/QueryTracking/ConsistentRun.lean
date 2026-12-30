/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.DeterminedCost
public import VCVio.OracleComp.QueryTracking.QueryLogCheck
import PolyFun.PFunctor.Free.Path.Observation

/-!
# Completed paths with consistent answers

A fixed answer function can select a completed path exactly when the path gives the same
answer to each repeated query, provided all answer types are nonempty. If every completed
path has this property, bounding the charge recorded by every fixed answer function bounds
all completed paths. Queries whose answers are determined may occur arbitrarily often.
-/

public section

open OracleSpec PFunctor.FreeM

namespace OracleComp

universe u v w

variable {ι : Type u} {spec : OracleSpec.{u, v} ι}

/-- A deterministic handler selects a given path exactly when the path's log is consistent.
Nonempty answer types supply values at queries that the path never makes. -/
theorem exists_ofHandler_eq_iff_consistent {α : Type w} [∀ t, Nonempty (spec.Range t)]
    (oa : OracleComp spec α) (path : Path oa) :
    (∃ ans : QueryImpl spec Id, Path.ofHandler (fun t => (ans t).run) oa = path) ↔
      QueryLog.Consistent (spec := spec) (Path.trace oa path).toList := by
  erw [QueryLog.consistent_iff_exists_answer (spec := spec)]
  exact ⟨fun ⟨ans, eq⟩ => ⟨fun t => (ans t).run,
      (Path.ofHandler_eq_iff _ oa path).mp eq⟩,
    fun ⟨ans, h⟩ => ⟨QueryImpl.ofFn ans, (Path.ofHandler_eq_iff _ oa path).mpr h⟩⟩

/-- A path is consistent if every query with more than one possible answer occurs at
most once. The indicator charge counts every occurrence of the given query. -/
theorem consistent_trace_of_charge_le_one {α : Type w} [DecidableEq ι]
    (oa : OracleComp spec α) (path : Path oa)
    (once : ∀ t : ι, ¬ Subsingleton (spec.Range t) →
      Path.charge (fun a => if a = t then 1 else 0) oa path ≤ (1 : ℕ)) :
    QueryLog.Consistent (spec := spec) (Path.trace oa path).toList := by
  let log : QueryLog spec := (Path.trace oa path).toList
  have first (t : ι) (ht : ¬ Subsingleton (spec.Range t)) (u : spec.Range t)
      (hu : ⟨t, u⟩ ∈ log) : log.getQueryValue? t 0 = some u := by
    have bound : log.countQ (· = t) ≤ 1 :=
      (countQ_trace oa path (· = t)).trans_le (once t ht)
    obtain ⟨before, after, cut⟩ := List.append_of_mem hu
    rw [cut, QueryLog.countQ_append, QueryLog.countQ_cons, ite_eq_left rfl] at bound
    have hz : QueryLog.countQ (spec := spec) before (· = t) = 0 := by omega
    rw [cut, ← hz]
    exact QueryLog.getQueryValue?_append_self_at_countQ before after t u
  rintro ⟨t, u⟩ hu ⟨s, v⟩ hv (e : t = s)
  subst s
  by_cases ht : Subsingleton (spec.Range t)
  · rw [Subsingleton.elim u v]
  · rw [Option.some.inj ((first t ht u hu).symm.trans (first t ht v hv))]

/-- When every path has a consistent log, a completed-path bound is equivalent to the
same bound on the charges recorded by all deterministic handlers. -/
theorem worstCaseCostBound_iff_forall_runAdd_le_of_consistent {α ω : Type v}
    [∀ t, Nonempty (spec.Range t)] [AddMonoid ω] [LE ω]
    (oa : OracleComp spec α) (cm : spec.Domain → ω) (B : ω)
    (consistent : ∀ path : Path oa, QueryLog.Consistent (spec := spec)
      (Path.trace oa path).toList) :
    WorstCaseCostBound oa cm B ↔
      ∀ ans : QueryImpl spec Id, (simulateQ (ans.withAddCost cm) oa).runAdd.2 ≤ B := by
  refine ⟨worstCaseCostBound_runAdd_withAddCost_le, fun h path => ?_⟩
  obtain ⟨ans, rfl⟩ := (exists_ofHandler_eq_iff_consistent oa path).mpr (consistent path)
  specialize h ans
  rw [AddWriterT.runAdd, QueryImpl.run_simulateQ_withAddCost_id] at h
  exact h

end OracleComp
