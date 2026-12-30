/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.DeterminedCost

/-!
# Folding a query log during execution

Each reply can update a statistic before the program proceeds to its next query.
`OracleComp.runFold` does so in a state handler. The result agrees with a left fold over
`OracleComp.runLog`, so a client can omit the intermediate list. A statistic can depend
on the reply and the order of the requests.

When each update adds the price of the query under a readout of the state,
`OracleComp.runFold_eq_withAddCost` identifies the result with writer instrumentation.
For a fixed set of counters `OracleComp.runCounts` updates a vector at the index
of each query. A counter is read by indexing the final vector.
-/

public section

open OracleSpec

universe u

namespace OracleComp

variable {ι α σ : Type u} {spec : OracleSpec.{u, u} ι}

/-- Update one accumulator with each query and its answer, in execution order. -/
def runFold (ans : QueryImpl spec Id) (step : σ → (t : spec.Domain) → spec.Range t → σ)
    (init : σ) (oa : OracleComp spec α) : α × σ :=
  let handler : QueryImpl spec (StateM σ) :=
    ans.postInsert fun t y => modify fun s => step s t y
  (simulateQ handler oa).run init

/-- Folding during execution produces the same result and state as recording the entire log
and then folding from its first entry to its last. -/
theorem runFold_eq_runLog (ans : QueryImpl spec Id)
    (step : σ → (t : spec.Domain) → spec.Range t → σ) (init : σ) (oa : OracleComp spec α) :
    runFold ans step init oa =
      (evalWithAnswerFn ans oa, (runLog ans oa).foldl (fun s e => step s e.1 e.2) init) := by
  induction oa using OracleComp.inductionOn generalizing init with
  | pure a => rw [runLog_pure]; rfl
  | query_bind t k ih =>
    simp only [runLog_query_bind, List.foldl_cons, runFold, simulateQ_bind, simulateQ_spec_query,
      QueryImpl.postInsert_apply]
    exact ih (ans t) (step init t (ans t))

/-- A state update that adds the query price under `read` implements the same ordered cost
as the writer, starting with the price of the initial state. -/
theorem runFold_eq_withAddCost {ω : Type u} [AddMonoid ω] (ans : QueryImpl spec Id)
    (step : σ → (t : spec.Domain) → spec.Range t → σ) (read : σ → ω)
    (price : spec.Domain → ω) (update : ∀ s t y, read (step s t y) = read s + price t)
    (init : σ) (oa : OracleComp spec α) :
    Prod.map id read (runFold ans step init oa) =
      Prod.map id (read init + ·) (simulateQ (ans.withAddCost price) oa).runAdd := by
  rw [runFold_eq_runLog, runAdd_withAddCost_eq_runLog]
  refine Prod.ext rfl ?_
  change read ((runLog ans oa).foldl (fun s e => step s e.1 e.2) init) =
    read init + ((runLog ans oa).map fun e => price e.1).sum
  rw [List.sum_eq_foldr, ← List.foldl_eq_apply_foldr (f := (· + ·)) (x := read init),
    List.foldl_map]
  exact (List.foldl_hom read fun s e => (update s e.1 e.2).symm).symm

section

variable {ι α K : Type} {spec : OracleSpec ι} {n : ℕ}

/-- Count queries by kind. Each query increments one vector entry. Kinds can group many
distinct queries together, and the vector can have unused slots. -/
def runCounts (ans : QueryImpl spec Id) (slot : K ↪ Fin n) (kind : spec.Domain → K)
    (oa : OracleComp spec α) : α × (K → ℕ) :=
  let run := runFold ans
    (fun (v : Vector ℕ n) q _ => v.modify (slot (kind q)) (· + 1)) (Vector.replicate n 0) oa
  Prod.map id (fun v i => v[(slot i).val]) run

/-- Each counter agrees with the corresponding coordinate of the additive writer. -/
theorem runCounts_eq_withAddCost [DecidableEq K] (ans : QueryImpl spec Id) (slot : K ↪ Fin n)
    (kind : spec.Domain → K) (oa : OracleComp spec α) :
    runCounts ans slot kind oa =
      (simulateQ (ans.withAddCost fun t i => if i = kind t then 1 else 0) oa).runAdd := by
  let read (v : Vector ℕ n) := fun i => v[(slot i).val]
  let step := fun (v : Vector ℕ n) (q : spec.Domain) (_ : spec.Range q) =>
    v.modify (slot (kind q)) (· + 1)
  have update (v) (t) (y) :
      read (step v t y) = read v + (fun i => if i = kind t then 1 else 0) := by
    funext i
    by_cases h : i = kind t
    · simp [h, read, step]
    · simp [h, read, step, Fin.val_inj, Ne.symm h]
  have zero : read (Vector.replicate n 0) = 0 := by funext i; simp [read]
  have h := runFold_eq_withAddCost ans step read _ update (Vector.replicate n 0) oa
  rw [zero] at h
  refine h.trans ?_
  exact Prod.ext rfl (zero_add _)

end

end OracleComp
