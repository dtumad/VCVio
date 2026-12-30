/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.CountingOracle.Core
public import VCVio.OracleComp.QueryTracking.RunLog
import PolyFun.PFunctor.Handler.Instrumentation.Free
import PolyFun.PFunctor.Handler.Meter

/-!
# Folding a query log during execution

`OracleComp.runFold` updates one state after each reply. For any lawful base monad
the result and state agree with a left fold over the complete log on each return.
An update may inspect the query and its reply. Failure in the base monad can discard
the final state just as it can discard the log.

`OracleComp.runFold_eq_withAddCost` compares the state with a writer when each
update adds the price of one query. `OracleComp.runCounts` uses this law to count
queries by kind in a vector. The result agrees with writing one `QueryCount.single`
per query, including repeated requests.
-/

public section

open OracleSpec

universe u v uι

namespace OracleComp

section

variable {α σ : Type u} {m : Type u → Type v} [Monad m]

variable {ι : Type uι} {spec : OracleSpec.{uι, u} ι}

/-- Update one accumulator with each query and its answer, in execution order. -/
def runFold (ans : QueryImpl spec m) (step : σ → (t : spec.Domain) → spec.Range t → σ)
    (init : σ) (oa : OracleComp spec α) : m (α × σ) :=
  let handler : QueryImpl spec (StateT σ m) :=
    ans.postInsert fun t y => modify fun s => step s t y
  (simulateQ handler oa).run init

/-- The writer adds the prices on the right, beginning with the initial readout. -/
theorem runFold_eq_withAddCost [LawfulMonad m] {ω : Type u} [AddMonoid ω]
    (ans : QueryImpl spec m) (step : σ → (t : spec.Domain) → spec.Range t → σ) (read : σ → ω)
    (price : spec.Domain → ω) (update : ∀ s t y, read (step s t y) = read s + price t)
    (init : σ) (oa : OracleComp spec α) :
    Prod.map id read <$> runFold ans step init oa =
      Prod.map id (read init + ·) <$> (simulateQ (ans.withAddCost price) oa).runAdd := by
  rw [AddWriterT.runAdd, Functor.map_map, QueryImpl.withAddCost_eq_withChargeW]
  refine Eq.trans ?_ (PFunctor.Handler.run_liftM_withCharge ans.toHandler price oa (read init))
  let h : PFunctor.Handler (StateT σ m) spec.toPFunctor :=
    ans.toHandler.postInsert fun t y => modify fun s => step s t y
  refine PFunctor.Handler.Stateful.run_map_eq_of_apply_map_eq h
    (ans.toHandler.withCharge price) read (fun t s => ?_) oa init
  simp [h, Functor.map_map, update]

end

section

variable {α σ : Type u} {m : Type u → Type v} [Monad m]
variable {ι : Type u} {spec : OracleSpec.{u, u} ι}

/-- Folding during execution agrees with logging the replies and folding afterwards. -/
theorem runFold_eq_withLogging [LawfulMonad m] (ans : QueryImpl spec m)
    (step : σ → (t : spec.Domain) → spec.Range t → σ) (init : σ) (oa : OracleComp spec α) :
    runFold ans step init oa =
      (fun y => (y.1, y.2.foldl (fun s e => step s e.1 e.2) init)) <$>
        (simulateQ ans.withLogging oa).run :=
  PFunctor.Handler.run_liftM_postInsert_eq_foldl ans.toHandler
    (fun t y => (⟨t, y⟩ : (t : spec.Domain) × spec.Range t))
    (fun s e => step s e.1 e.2) init oa

/-- Fixed replies identify the log in this equality with `runLog`. -/
theorem runFold_eq_runLog (ans : QueryImpl spec Id)
    (step : σ → (t : spec.Domain) → spec.Range t → σ) (init : σ) (oa : OracleComp spec α) :
    runFold ans step init oa =
      (evalWithAnswerFn ans oa, (runLog ans oa).foldl (fun s e => step s e.1 e.2) init) := by
  rw [runFold_eq_withLogging, run_simulateQ_withLogging_eq_runLog]
  rfl

end

section

variable {ι : Type uι} {α K : Type} {spec : OracleSpec.{uι, 0} ι} {n : ℕ}
variable {m : Type → Type v} [Monad m]

/-- Count queries by kind. A kind can group many distinct queries, and the vector can have
unused slots. -/
def runCounts (ans : QueryImpl spec m) (slot : K ↪ Fin n) (kind : spec.Domain → K)
    (oa : OracleComp spec α) : m (α × QueryCount K) :=
  let run := runFold ans
    (fun (v : Vector ℕ n) q _ => v.modify (slot (kind q)) (· + 1)) (Vector.replicate n 0) oa
  Prod.map id (fun v i => v[(slot i).val]) <$> run

/-- Each counter agrees with the corresponding coordinate of the additive writer. -/
theorem runCounts_eq_withAddCost [LawfulMonad m] [DecidableEq K] (ans : QueryImpl spec m)
    (slot : K ↪ Fin n) (kind : spec.Domain → K) (oa : OracleComp spec α) :
    runCounts ans slot kind oa =
      (simulateQ (ans.withAddCost fun t => QueryCount.single (kind t)) oa).runAdd := by
  let read (v : Vector ℕ n) : QueryCount K := fun i => v[(slot i).val]
  let step := fun (v : Vector ℕ n) (q : spec.Domain) (_ : spec.Range q) =>
    v.modify (slot (kind q)) (· + 1)
  have update (v) (t) (y) :
      read (step v t y) = read v + QueryCount.single (kind t) := by
    funext i
    by_cases h : i = kind t
    · simp [h, read, step, QueryCount.single]
    · simp [h, read, step, Fin.val_inj, Ne.symm h, QueryCount.single]
  have zero : read (Vector.replicate n 0) = 0 := by funext i; simp [read]
  have h := runFold_eq_withAddCost ans step read _ update (Vector.replicate n 0) oa
  rw [zero, show (fun x : QueryCount K => 0 + x) = id from funext zero_add,
    Prod.map_id, id_map] at h
  exact h

end

end OracleComp
