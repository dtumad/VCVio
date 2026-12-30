/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
import VCVio.OracleComp.Coinductive.DynSystem
public import VCVio.OracleComp.QueryTracking.RunLog
import VCVio.OracleComp.QueryTracking.ConsistentRun
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Run logs, handler bounds and unqueried cache entries

Concrete checks of `OracleComp.runLog` and of the query-bound, probability and cache lemmas around
it. Each bound comes with a case showing that it is attained or that its hypothesis is needed.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace VCVioTest.RunLog

/-- Query the point `true`, then query the answer. -/
@[expose] def twoQueries : OracleComp (Bool →ₒ Bool) Bool := do
  let b ← liftM ((Bool →ₒ Bool).query true)
  liftM ((Bool →ₒ Bool).query b)

/-- Query the point `true` once. -/
@[expose] def queryTrue : OracleComp (Bool →ₒ Bool) Bool := liftM ((Bool →ₒ Bool).query true)

/-- Answer every query `true`. -/
@[expose] def allTrue : QueryImpl (Bool →ₒ Bool) Id where
  toFun _ := true

/-- Answer every query `false`. -/
@[expose] def allFalse : QueryImpl (Bool →ₒ Bool) Id where
  toFun _ := false

/-- Answer every query with itself. -/
@[expose] def echo : QueryImpl (Bool →ₒ Bool) Id where
  toFun b := b

/-- Answer a query by asking it twice and returning the second answer. -/
@[expose] def twice : QueryImpl (Bool →ₒ Bool) (OracleComp (Bool →ₒ Bool)) where
  toFun t := do
  let _ ← liftM ((Bool →ₒ Bool).query t)
  liftM ((Bool →ₒ Bool).query t)

/-- Keep the log entries at the point `true`. -/
@[expose] def atTrue : ((t : (Bool →ₒ Bool).Domain) × (Bool →ₒ Bool).Range t) → Option Unit :=
  fun e => if e.1 = true then some () else none

/-! ## Logs -/

-- The handler visits the same position twice. Total and predicate bounds both count it twice.
example :
    let h := OracleHandler.ofFn (spec := Bool →ₒ Bool) fun _ => true
    stepsToHalt h twoQueries = 2 ∧
      (transcript h twoQueries).countQ (· = true) = 2 ∧
      transcript h twoQueries = runLog allTrue twoQueries := by
  refine ⟨rfl, rfl, ?_⟩
  rw [runLog_eq_trace]
  rfl

-- The first answer changes the second position on the same program.
example :
    let h := OracleHandler.ofFn (spec := Bool →ₒ Bool) fun _ => false
    stepsToHalt h twoQueries = 2 ∧
      (transcript h twoQueries).countQ (· = true) = 1 ∧
      transcript h twoQueries = [⟨true, false⟩, ⟨false, false⟩] :=
  ⟨rfl, rfl, rfl⟩

-- Flip each query and return the first bit of the reply. The first projected bit
-- determines the next query, while the runtime path retains both bits of each reply.
example :
    let hs : (Bool →ₒ Bool) ⊂ₒ (Bool →ₒ (Bool × Bool)) := {
      monadLift q := ⟨!q.input, q.cont ∘ Prod.fst⟩
      onQuery := Bool.not
      onResponse _ := Prod.fst }
    let H := OracleHandler.ofFn (spec := Bool →ₒ (Bool × Bool)) fun t => (t, !t)
    runAlong hs H twoQueries = ⟨(false, true), (true, false), ⟨⟩⟩ ∧
      PFunctor.FreeM.outputAlong hs.toLens twoQueries (runAlong hs H twoQueries) = true := by
  refine ⟨rfl, ?_⟩
  rw [outputAlong_runAlong]
  rfl

-- The log records each query with its answer, oldest first.
example : runLog allTrue twoQueries = [⟨true, true⟩, ⟨true, true⟩] := by
  simp [twoQueries, allTrue]

example : runLog allFalse twoQueries = [⟨true, false⟩, ⟨false, false⟩] := by
  simp [twoQueries, allFalse]

-- Requesting the same position twice incurs its price twice.
example : (simulateQ (allTrue.withAddCost fun t => if t then 2 else 5) twoQueries).runAdd =
    (true, 4) := by
  rw [runAdd_withAddCost_eq_runLog]
  simp [twoQueries, allTrue]

-- A noncommutative price records the order of the adaptive requests.
example : (simulateQ (allFalse.withAddCost fun t => Additive.ofMul (FreeMonoid.of t))
    twoQueries).runAdd = (false, Additive.ofMul (FreeMonoid.of true * FreeMonoid.of false)) := by
  rw [runAdd_withAddCost_eq_runLog]
  simp [twoQueries, allFalse]

-- Require the price to be exactly one word. It matches the all-false run but rules out
-- the other path, where the second request repeats the first.
example :
    letI : LE (Additive (FreeMonoid Bool)) := ⟨Eq⟩
    ¬ WorstCaseCostBound twoQueries (fun t => Additive.ofMul (FreeMonoid.of t))
      (Additive.ofMul (FreeMonoid.of true * FreeMonoid.of false)) := by
  let _ : LE (Additive (FreeMonoid Bool)) := ⟨Eq⟩
  intro h
  have cost := worstCaseCostBound_runAdd_withAddCost_le h allTrue
  rw [runAdd_withAddCost_eq_runLog] at cost
  change _ = _ at cost
  simp [twoQueries, allTrue, FreeMonoid.of_injective.eq_iff] at cost

-- Progress makes the prefix and completed bounds equivalent for any canonical preorder.
example {ω : Type} [AddMonoid ω] [Preorder ω] [CanonicallyOrderedAdd ω]
    (price : Bool → ω) (b : ω) :
    twoQueries.IsChargeBound price b ↔ WorstCaseCostBound twoQueries price b :=
  ⟨worstCaseCostBound_of_isChargeBound, fun h =>
    h.toIsChargeBound (PFunctor.FreeM.programProgress_of_nonempty twoQueries)⟩

-- Logging and answering gives the run paired with its log, and logging adds no query.
example : evalWithAnswerFn allFalse twoQueries.withQueryLog =
    (false, [⟨true, false⟩, ⟨false, false⟩]) := by
  simp [twoQueries, allFalse]

example : runLog allTrue twoQueries.withQueryLog = runLog allTrue twoQueries :=
  runLog_withQueryLog _ _

-- The log of a simulation concatenates the handler's logs.
example : runLog allTrue (simulateQ twice queryTrue) = [⟨true, true⟩, ⟨true, true⟩] := by
  rw [runLog_simulateQ]
  simp [queryTrue, twice, allTrue]

-- A family runs to the function of its members' runs and logs them in index order; `echo`
-- separates the members, and the member at index one makes no query.
example :
    evalWithAnswerFn echo (Fin.mOfFn 3 fun i : Fin 3 =>
      if i = 1 then pure true else liftM ((Bool →ₒ Bool).query (i = 0))) =
      fun i => if i = 1 then true else (i = 0 : Bool) := by
  rw [evalWithAnswerFn_fin_mOfFn]
  funext i
  fin_cases i <;> simp [echo]

example :
    runLog echo (Fin.mOfFn 3 fun i : Fin 3 =>
      if i = 1 then pure true else liftM ((Bool →ₒ Bool).query (i = 0))) =
      [⟨true, true⟩, ⟨false, false⟩] := by
  rw [runLog_fin_mOfFn]
  simp [List.ofFn_succ, echo]

example (f : Fin 0 → OracleComp (Bool →ₒ Bool) Bool) : runLog echo (Fin.mOfFn 0 f) = [] := by
  rw [runLog_fin_mOfFn, List.ofFn_zero, List.flatten_nil]

example (f : Fin 0 → OracleComp (Bool →ₒ Bool) Bool) :
    evalWithAnswerFn echo (Fin.mOfFn 0 f) = Fin.elim0 := by
  rw [evalWithAnswerFn_fin_mOfFn]
  exact funext fun i => i.elim0

/-! ## Agreeing answers -/

-- `allTrue` and `echo` agree at `true`, the only point the run with `allTrue` queries.
example : evalWithAnswerFn allTrue twoQueries = evalWithAnswerFn echo twoQueries :=
  evalWithAnswerFn_eq_of_forall_mem_runLog fun e he => by
    simp only [twoQueries, allTrue, runLog_query_bind, runLog_query, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

example : runLog allTrue twoQueries = runLog echo twoQueries :=
  runLog_eq_of_forall_mem_runLog fun e he => by
    simp only [twoQueries, allTrue, runLog_query_bind, runLog_query, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

-- Answers that differ at a queried point can change the run.
example : evalWithAnswerFn allTrue twoQueries ≠ evalWithAnswerFn allFalse twoQueries := by
  simp [twoQueries, allTrue, allFalse]

-- A program querying only `true` has the same run and log under answers agreeing at `true`.
example : evalWithAnswerFn allTrue queryTrue = evalWithAnswerFn echo queryTrue :=
  evalWithAnswerFn_eq_of_allQueriesSatisfy (P := (· = true)) (fun t ht => by subst ht; rfl)
    (by simp [queryTrue])

example : runLog allTrue queryTrue = runLog echo queryTrue :=
  runLog_eq_of_allQueriesSatisfy (P := (· = true)) (fun t ht => by subst ht; rfl)
    (by simp [queryTrue])

-- The same answers differ off `true`, so the program's predicate is needed.
example : evalWithAnswerFn allTrue (liftM ((Bool →ₒ Bool).query false)) ≠
    evalWithAnswerFn echo (liftM ((Bool →ₒ Bool).query false)) := by
  simp [allTrue, echo]

/-! ## Query bounds -/

/-- `twoQueries` makes at most two queries at `true`. -/
theorem twoQueries_bound : twoQueries.IsQueryBoundP (· = true) 2 := by
  simp only [twoQueries, isQueryBoundP_query_bind_iff, isQueryBoundP_query_iff]
  exact ⟨Or.inr (by decide), fun u => fun _ => by split_ifs <;> decide⟩

-- The run with `allTrue` attains the bound, so `twoQueries` makes two queries at `true`.
example : ((runLog allTrue twoQueries).filterMap atTrue).length = 2 := by
  simp [twoQueries, allTrue, atTrue]

example : ¬ twoQueries.IsQueryBoundP (· = true) 1 := fun h => by
  have := length_filterMap_runLog_le allTrue atTrue
    (fun e he => by simpa [atTrue] using he) h
  simp [twoQueries, allTrue, atTrue] at this

-- Sequencing with a weakened sum.
example : (queryTrue >>= fun _ => queryTrue).IsQueryBoundP (· = true) 3 :=
  isQueryBoundP_bind_le (n := 1) (m := 1) (by simp [queryTrue])
    (fun _ _ => by simp [queryTrue]) (by decide)

-- `twice` makes two queries at `true` for a query at `true`, and none for a query at `false`.
theorem twice_simulateQ_bound : (simulateQ twice queryTrue).IsQueryBoundP (· = true) 2 := by
  refine IsQueryBoundP.simulateQ_of_step_le (p := (· = true)) (n := 1) (cost := 2) ?_ ?_ ?_
  · simp [queryTrue]
  · rintro t rfl
    simp [twice]
  · rintro t ht
    simp only [Bool.not_eq_true] at ht
    subst ht
    simp [twice]

-- The multiplied bound is attained.
example : ¬ (simulateQ twice queryTrue).IsQueryBoundP (· = true) 1 := fun h => by
  have := length_filterMap_runLog_le allTrue atTrue
    (fun e he => by simpa [atTrue] using he) h
  rw [runLog_simulateQ] at this
  simp [queryTrue, twice, allTrue, atTrue] at this

-- Logging and mapping keep query bounds and query predicates.
example : twoQueries.withQueryLog.IsQueryBoundP (· = true) 2 :=
  (isQueryBoundP_withQueryLog_iff _ _ _).2 twoQueries_bound

example : (Prod.fst <$> queryTrue.withQueryLog).AllQueriesSatisfy (· = true) := by
  rw [allQueriesSatisfy_map_iff, allQueriesSatisfy_withQueryLog_iff]
  simp [queryTrue]

example : ¬ twoQueries.withQueryLog.AllQueriesSatisfy (· = true) := by
  rw [allQueriesSatisfy_withQueryLog_iff]
  simp [twoQueries]

/-! ## Fixed answers in a lawful monad -/

example : simulateQ ⟨fun t => (pure (allFalse t) : Option Bool)⟩ twoQueries =
    some (evalWithAnswerFn allFalse twoQueries) :=
  simulateQ_pure_eq_evalWithAnswerFn allFalse twoQueries

/-! ## Probability bounds -/

-- The union bound over a list counts a repeated event twice; the empty list bounds by zero.
example (mx : ProbComp Bool) (E : ℕ → Bool → Prop) :
    Pr{let b ← mx}[∃ i ∈ [0, 1, 1], E i b] ≤
      Pr{let b ← mx}[E 0 b] + (Pr{let b ← mx}[E 1 b] + (Pr{let b ← mx}[E 1 b] + 0)) :=
  prEvent_exists_list_le [0, 1, 1] mx E

example (mx : ProbComp Bool) (E : ℕ → Bool → Prop) :
    Pr{let b ← mx}[∃ i ∈ ([] : List ℕ), E i b] ≤ 0 :=
  prEvent_exists_list_le [] mx E

-- An event is bounded through an implication off a third event.
example (mx : ProbComp Bool) :
    Pr{let b ← mx}[b = true] ≤ Pr{let _ ← mx}[False] + Pr{let b ← mx}[b = true] :=
  prEvent_le_prEvent_add_prEvent_of_imp mx fun _ h hr => hr h

-- Without the implication the bound fails: a sure event is not bounded by two null ones.
example : ¬ Pr{let _ ← (pure () : ProbComp Unit)}[True] ≤
    Pr{let _ ← (pure () : ProbComp Unit)}[False] +
      Pr{let _ ← (pure () : ProbComp Unit)}[False] := by
  simp

-- The distance bound is attained: the third event carries the whole distance.
example : ENNReal.absDiff Pr{let _ ← (pure () : ProbComp Unit)}[True]
      Pr{let _ ← (pure () : ProbComp Unit)}[False] =
    ENNReal.absDiff Pr{let _ ← (pure () : ProbComp Unit)}[True ∧ ¬ True]
      Pr{let _ ← (pure () : ProbComp Unit)}[False ∧ ¬ True] +
      Pr{let _ ← (pure () : ProbComp Unit)}[True] := by
  simp

example (mx : ProbComp Bool) (p q r : Bool → Prop) :
    ENNReal.absDiff Pr{let b ← mx}[p b] Pr{let b ← mx}[q b] ≤
      ENNReal.absDiff Pr{let b ← mx}[p b ∧ ¬ r b] Pr{let b ← mx}[q b ∧ ¬ r b] +
        Pr{let b ← mx}[r b] :=
  absDiff_prEvent_le_absDiff_prEvent_and_not_add mx p q r

-- `simp` closes a two-step null event.
example : Pr{let _ ← $ᵗ Bool; let _ ← $ᵗ Bool}[False] = 0 := by simp

/-! ## Unqueried cache entries -/

/-- A cache answering `true` at the point `false`. -/
@[expose] def cacheT : (Bool →ₒ Bool).QueryCache :=
  (∅ : (Bool →ₒ Bool).QueryCache).cacheQuery false true

/-- A cache answering `false` at the point `false`; it differs from `cacheT` only there. -/
@[expose] def cacheF : (Bool →ₒ Bool).QueryCache :=
  (∅ : (Bool →ₒ Bool).QueryCache).cacheQuery false false

-- A cached run with fixed answers that never queries `false` ignores the cache there.
example : Prod.fst <$> (simulateQ allTrue.withCaching queryTrue).run cacheT =
    Prod.fst <$> (simulateQ allTrue.withCaching queryTrue).run cacheF :=
  QueryImpl.fst_map_run_simulateQ_withCaching_eq_of_allQueriesSatisfy allTrue
    (P := (· = true)) (by simp [queryTrue])
    (fun t ht => by subst ht; simp [cacheT, cacheF])

-- A run that queries `false` reads the cache there.
example : Prod.fst <$> (simulateQ allTrue.withCaching (liftM ((Bool →ₒ Bool).query false))).run
      cacheT ≠
    Prod.fst <$> (simulateQ allTrue.withCaching (liftM ((Bool →ₒ Bool).query false))).run
      cacheF := by
  simp [cacheT, cacheF]

/-- Hash the point `true` in the random oracle model. -/
@[expose] def hashTrue : OracleComp (unifSpec + (Bool →ₒ Bool)) Bool :=
  liftM ((unifSpec + (Bool →ₒ Bool)).query (.inr true))

/-- Hash the point `false` in the random oracle model. -/
@[expose] def hashFalse : OracleComp (unifSpec + (Bool →ₒ Bool)) Bool :=
  liftM ((unifSpec + (Bool →ₒ Bool)).query (.inr false))

-- The random oracle's answer at a point the program never hashes does not matter.
example : Prod.fst <$> (simulateQ (Bool →ₒ Bool).romImpl hashTrue).run cacheT =
    Prod.fst <$> (simulateQ (Bool →ₒ Bool).romImpl hashTrue).run cacheF :=
  fst_map_run_simulateQ_romImpl_eq_of_allQueriesSatisfy (P := (· = true))
    (by simp [hashTrue]) (fun t ht => by subst ht; simp [cacheT, cacheF])

-- At a point the program hashes, it does.
example : Prod.fst <$> (simulateQ (Bool →ₒ Bool).romImpl hashFalse).run cacheT ≠
    Prod.fst <$> (simulateQ (Bool →ₒ Bool).romImpl hashFalse).run cacheF := by
  simp [hashFalse, cacheT, cacheF]

/-! ## When fixed answers cover the whole tree -/

open PFunctor.FreeM

-- The second request may be repeated because its response is unique.
private def bits : OracleSpec Bool
  | true => Bool
  | false => Unit

private def bitAndTwoTicks : OracleComp bits Bool :=
  PFunctor.FreeM.liftBind true fun b =>
    PFunctor.FreeM.liftBind false fun _ =>
      PFunctor.FreeM.liftBind false fun _ => .pure b

example (c : Bool → ℕ) (B : ℕ) :
    WorstCaseCostBound bitAndTwoTicks c B ↔ ∀ a : QueryImpl bits Id,
      (simulateQ (a.withAddCost c) bitAndTwoTicks).runAdd.2 ≤ B := by
  let : ∀ t, Nonempty (bits.Range t) := by
    intro t
    cases t
    · exact ⟨()⟩
    · exact ⟨false⟩
  apply worstCaseCostBound_iff_forall_runAdd_le_of_consistent
  intro r
  apply consistent_trace_of_charge_le_one
  rintro (_ | _) h
  · exact (h (inferInstanceAs (Subsingleton Unit))).elim
  · rcases r with ⟨b, u, v, ⟨⟩⟩
    exact le_rfl

-- A third query is possible only after conflicting answers to the same first query.
private def extraIfChanged : OracleComp (Bool →ₒ Bool) Bool := do
  let b ← liftM ((Bool →ₒ Bool).query true)
  let c ← liftM ((Bool →ₒ Bool).query true)
  if b = c then pure b else liftM ((Bool →ₒ Bool).query false)

example : (∀ a : QueryImpl (Bool →ₒ Bool) Id,
      (simulateQ (a.withAddCost fun _ => (1 : ℕ)) extraIfChanged).runAdd.2 = 2) ∧
    ¬ WorstCaseCostBound extraIfChanged (fun _ => (1 : ℕ)) 2 := by
  constructor
  · intro a
    rw [runAdd_withAddCost_eq_runLog]
    simp [extraIfChanged]
  · intro h
    exact (by decide : ¬ 3 ≤ 2) (h ⟨true, false, true, ⟨⟩⟩)

example : ¬ ∃ a : QueryImpl (Bool →ₒ Bool) Id,
    Path.ofHandler (fun t => (a t).run) extraIfChanged = ⟨true, false, true, ⟨⟩⟩ := by
  intro ex
  have h := (exists_ofHandler_eq_iff_consistent extraIfChanged ⟨true, false, true, ⟨⟩⟩).mp ex
  have eq := h ⟨true, true⟩ (by exact List.mem_cons_self) ⟨true, false⟩
    (by exact List.mem_cons_of_mem _ List.mem_cons_self) rfl
  exact (by decide : true ≠ false) (eq_of_heq (Sigma.mk.inj eq).2)

-- The same conflicting trace fails rechecking with every fixed table.
example : ¬ ∃ f : Bool → Bool, evalWithAnswerFn (QueryImpl.ofFn f)
    (QueryLog.recheck (spec := Bool →ₒ Bool) [⟨true, true⟩, ⟨true, false⟩]) = true := by
  rw [← QueryLog.consistent_iff_exists_recheck]
  simp [QueryLog.consistent_iff]

-- A completed run may omit an unanswerable query. The empty log is consistent, but a
-- total handler would have to supply a value of Empty.
example : QueryLog.Consistent (spec := Unit →ₒ Empty)
      (Path.trace (pure () : OracleComp (Unit →ₒ Empty) Unit) ⟨⟩).toList ∧
    ¬ Nonempty (QueryImpl (Unit →ₒ Empty) Id) :=
  ⟨fun _ h => (List.not_mem_nil h).elim, fun ⟨a⟩ => (a ()).run.elim⟩


end VCVioTest.RunLog
