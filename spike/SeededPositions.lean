/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

import VCVio.OracleComp.QueryTracking.SeededOracle
import VCVio.OracleComp.Coercions.SubSpec.Measure
import PolyFun.PFunctor.Supply.Sample

/-!
# The seeded oracle as a run against a supply

A seed is a supply of answers for the polynomial functor of the specification
(`PFunctor.Supply spec.toPFunctor`), and the seeded oracle runs a computation against it with
calls once a position runs out (`PFunctor.Supply.runOr`). Sampling a supply first and running the
seeded oracle on it then has the output measure of the computation, for any answer measures on
countable answers (`evalDist_sample_bind_run'_seededOracle`): PolyFun's eager-equals-lazy
theorem. Under uniform answer measures, `generateSeed` is such a sampling, because a lifted
uniform sample is a query (`evalDist_liftComp_generateSeed_bind`). The seeded theorems of
`SeededOracle.lean` follow.
-/

open OracleSpec OracleComp MeasureTheory

namespace SeededPositions

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}

/-- The seeded oracle runs a computation against its seed as a supply. -/
theorem run'_simulateQ_seededOracle {α : Type} (oa : OracleComp spec α) (seed : QuerySeed spec) :
    (simulateQ spec.seededOracle oa).run' seed =
      (Prod.fst <$> PFunctor.Supply.runOr (P := spec.toPFunctor) oa seed :
        OracleComp spec α) := by
  induction oa using OracleComp.inductionOn generalizing seed with
  | pure x => rfl
  | query_bind t mx ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
      OracleQuery.input_query, id_map]
    rw [seededOracle.run'_bind_query_eq_pop t mx]
    change _ = (Prod.fst <$> PFunctor.Supply.runOr (P := spec.toPFunctor)
      (PFunctor.FreeM.liftBind t mx) seed : OracleComp spec α)
    cases h : seed t with
    | nil =>
      have e : PFunctor.Supply.runOr (P := spec.toPFunctor) (PFunctor.FreeM.liftBind t mx) seed =
          PFunctor.FreeM.liftBind t fun u =>
            PFunctor.Supply.runOr (P := spec.toPFunctor) (mx u) seed :=
        @PFunctor.Supply.runOr_liftBind_of_nil spec.toPFunctor _ α t mx seed h
      rw [show seed.pop t = none by simp [QuerySeed.pop, h]]
      refine (congrArg (fun k => (liftM (OracleSpec.query t) : OracleComp spec _) >>= k)
        (funext fun u => ih u seed)).trans ?_
      exact (congrArg (fun p => (Prod.fst <$> p : OracleComp spec α)) e).symm
    | cons u us =>
      have e : PFunctor.Supply.runOr (P := spec.toPFunctor) (PFunctor.FreeM.liftBind t mx) seed =
          PFunctor.Supply.runOr (P := spec.toPFunctor) (mx u)
            (PFunctor.Supply.update (P := spec.toPFunctor) seed t us) :=
        @PFunctor.Supply.runOr_liftBind_of_cons spec.toPFunctor _ α t mx seed u us h
      rw [show seed.pop t = some (u, seed.update t us) by simp [QuerySeed.pop, h]]
      exact (ih u _).trans (congrArg (fun p => (Prod.fst <$> p : OracleComp spec α)) e).symm

/-- **Eager equals lazy for the seeded oracle.** For any answer measures on countable answers,
sampling a seed with one query for each listed position and running the seeded oracle on it has
the output measure of the computation. -/
theorem evalDist_sample_bind_run'_seededOracle [spec.AnswerMeasure]
    [∀ t, Countable (spec.Range t)] (positions : List ι) {α : Type} [MeasurableSpace α]
    (oa : OracleComp spec α) :
    𝒟[(PFunctor.Supply.sample (P := spec.toPFunctor) positions : OracleComp spec (QuerySeed spec))
      >>= fun seed => (simulateQ spec.seededOracle oa).run' seed] = 𝒟[oa] := by
  have hk : (fun seed : QuerySeed spec => (simulateQ spec.seededOracle oa).run' seed) =
      fun seed => (Prod.fst <$> PFunctor.Supply.runOr (P := spec.toPFunctor) oa seed :
        OracleComp spec α) :=
    funext fun seed => run'_simulateQ_seededOracle oa seed
  refine (congrArg (fun k => 𝒟[(PFunctor.Supply.sample (P := spec.toPFunctor) positions :
    OracleComp spec (QuerySeed spec)) >>= k]) hk).trans ?_
  let _ : ∀ t, MeasurableSpace (spec.toPFunctor.B t) := fun _ => ⊤
  have _ : ∀ t, MeasurableSingletonClass (spec.toPFunctor.B t) := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ t, Countable (spec.toPFunctor.B t) := ‹_›
  exact PFunctor.Supply.measureFold_sample_bind_runOr AnswerMeasure.toMeasure positions oa

/-! ## `generateSeed` samples a supply -/

private theorem prependValues_cons (rest : QuerySeed spec) {j : ι} (x : spec.Range j)
    (xs : List (spec.Range j)) :
    rest.prependValues (x :: xs) =
      PFunctor.Supply.cons (P := spec.toPFunctor) (rest.prependValues xs) j x := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [QuerySeed.prependValues, PFunctor.Supply.cons, QuerySeed.update]
  · simp [QuerySeed.prependValues, PFunctor.Supply.cons, QuerySeed.update, hi]

private theorem prependValues_nil (rest : QuerySeed spec) (j : ι) :
    rest.prependValues ([] : List (spec.Range j)) = rest := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [QuerySeed.prependValues, QuerySeed.update]
  · simp [QuerySeed.prependValues, QuerySeed.update, hi]

section Generate

variable [∀ i, SampleableType (spec.Range i)] [unifSpec ⊂ₒ spec] [unifSpec ˡ⊂ₒ spec]
  [spec.UniformAnswerMeasure]

/-- The positions `generateSeed` samples: for each listed index `j`, `qc j` entries `j`. -/
def seedPositions (qc : ι → ℕ) (js : List ι) : List ι :=
  js.flatMap fun j => List.replicate (qc j) j

omit [DecidableEq ι] in
/-- A lifted uniform sample is a query. -/
theorem evalDist_liftComp_uniformSample_bind {β : Type} [MeasurableSpace β] (j : ι)
    (g : spec.Range j → OracleComp spec β) :
    𝒟[liftComp ($ᵗ spec.Range j) spec >>= g] =
      𝒟[(liftM (OracleSpec.query j) : OracleComp spec (spec.Range j)) >>= g] := by
  let _ : MeasurableSpace (spec.Range j) := ⊤
  exact evalDist_bind_eq_query_bind_of_uniform j _
    (by rw [evalDist_liftComp_uniform, SampleableType.evalDist_uniformSample]) g g fun _ => rfl

private theorem evalDist_replicate_bind (j : ι) {β : Type} [MeasurableSpace β]
    (M : OracleComp spec (QuerySeed spec)) (ps : List ι)
    (hM : ∀ g : QuerySeed spec → OracleComp spec β, 𝒟[M >>= g] =
      𝒟[(PFunctor.Supply.sample (P := spec.toPFunctor) ps : OracleComp spec _) >>= g]) :
    ∀ (n : ℕ) (g : QuerySeed spec → OracleComp spec β),
      𝒟[liftComp (replicate n ($ᵗ spec.Range j)) spec >>= fun xs =>
          M >>= fun rest => g (rest.prependValues xs)] =
        𝒟[(PFunctor.Supply.sample (P := spec.toPFunctor) (List.replicate n j ++ ps) :
          OracleComp spec _) >>= g]
  | 0, g => by
      simp only [replicate, liftComp_pure, pure_bind, prependValues_nil, List.replicate_zero,
        List.nil_append]
      exact hM g
  | n + 1, g => by
      simp only [replicate, liftComp_bind, liftComp_pure, bind_assoc, pure_bind,
        prependValues_cons]
      rw [evalDist_liftComp_uniformSample_bind]
      change _ = 𝒟[(liftM (OracleSpec.query j) : OracleComp spec (spec.Range j)) >>= fun u =>
        (PFunctor.Supply.cons (P := spec.toPFunctor) · j u) <$>
          (PFunctor.Supply.sample (P := spec.toPFunctor) (List.replicate n j ++ ps) :
            OracleComp spec _) >>= g]
      refine evalDist_bind_congr _ _ _ fun u => ?_
      exact (evalDist_replicate_bind j M ps hM n
        fun s => g (PFunctor.Supply.cons (P := spec.toPFunctor) s j u)).trans
          (congrArg evalDist (bind_map_left _ _ _).symm)

/-- Under uniform answer measures, `generateSeed` lifted into the specification samples a supply
at `seedPositions qc js`. -/
theorem evalDist_liftComp_generateSeed_bind (qc : ι → ℕ) {β : Type} [MeasurableSpace β] :
    ∀ (js : List ι) (g : QuerySeed spec → OracleComp spec β),
      𝒟[liftComp (generateSeed spec qc js) spec >>= g] =
        𝒟[(PFunctor.Supply.sample (P := spec.toPFunctor) (seedPositions qc js) :
          OracleComp spec _) >>= g]
  | [], g => rfl
  | j :: js, g => by
      simp only [generateSeed, liftComp_bind, liftComp_pure, bind_assoc, pure_bind,
        seedPositions, List.flatMap_cons]
      exact evalDist_replicate_bind j _ _
        (fun g => evalDist_liftComp_generateSeed_bind qc js g) (qc j) g

/-- `seededOracle.evalDist_liftComp_generateSeed_bind_simulateQ_run'`, from the eager theorem. -/
theorem evalDist_liftComp_generateSeed_bind_simulateQ_run' (qc : ι → ℕ) (js : List ι)
    {α : Type} [MeasurableSpace α] (oa : OracleComp spec α) :
    𝒟[(do
      let seed ← liftComp (generateSeed spec qc js) spec
      (simulateQ seededOracle oa).run' seed : OracleComp spec α)] = 𝒟[oa] := by
  have _ : ∀ t, Countable (spec.Range t) := fun t =>
    haveI := UniformAnswerMeasure.finite_range (spec := spec) t; inferInstance
  rw [evalDist_liftComp_generateSeed_bind]
  exact evalDist_sample_bind_run'_seededOracle _ oa

example : type_of% @seededOracle.evalDist_liftComp_generateSeed_bind_simulateQ_run' :=
  evalDist_liftComp_generateSeed_bind_simulateQ_run'

/-- `seededOracle.evalDist_liftComp_uniformSample_bind_simulateQ_run'_addValue`, from the eager
theorem after a supply: one uniform answer appended to any seed is a fresh answer. -/
theorem evalDist_liftComp_uniformSample_bind_simulateQ_run'_addValue (σ : QuerySeed spec)
    (i : ι) {α : Type} [MeasurableSpace α] (oa : OracleComp spec α) :
    𝒟[(do
      let u ← liftComp ($ᵗ spec.Range i) spec
      (simulateQ seededOracle oa).run' (σ.addValue i u) : OracleComp spec α)] =
    𝒟[((simulateQ seededOracle oa).run' σ : OracleComp spec α)] := by
  have : ∀ t, Countable (spec.Range t) := fun t =>
    have := UniformAnswerMeasure.finite_range (spec := spec) t; inferInstance
  rw [evalDist_liftComp_uniformSample_bind, run'_simulateQ_seededOracle]
  let σ' : PFunctor.Supply spec.toPFunctor := σ
  have hk : (fun u => (simulateQ spec.seededOracle oa).run' (σ.addValue i u)) =
      fun u => (Prod.fst <$> PFunctor.Supply.runOr (P := spec.toPFunctor) oa
        (σ' ++ PFunctor.Supply.cons (P := spec.toPFunctor) ∅ i u) : OracleComp spec α) :=
    funext fun u => (run'_simulateQ_seededOracle oa _).trans (congrArg
      (fun s => (Prod.fst <$> PFunctor.Supply.runOr (P := spec.toPFunctor) oa s :
        OracleComp spec α)) (PFunctor.Supply.addValues_eq_append σ' u))
  refine (congrArg (fun k => 𝒟[(liftM (OracleSpec.query i) : OracleComp spec (spec.Range i))
    >>= k]) hk).trans ?_
  let _ : ∀ t, MeasurableSpace (spec.toPFunctor.B t) := fun _ => ⊤
  have _ : ∀ t, MeasurableSingletonClass (spec.toPFunctor.B t) := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ t, Countable (spec.toPFunctor.B t) := ‹_›
  exact PFunctor.Supply.measureFold_sample_bind_runOr_append AnswerMeasure.toMeasure σ' [i] oa

example : type_of% @seededOracle.evalDist_liftComp_uniformSample_bind_simulateQ_run'_addValue :=
  evalDist_liftComp_uniformSample_bind_simulateQ_run'_addValue

/-! ## The square step of the seeded forking lemma -/

/-- **The square step of the seeded forking lemma.** Under uniform answer measures, the square of
the probability of an event is at most the probability that it holds in both runs of the seeded
fork without its collision guard: one run against a generated seed, one against the seed cut
before answer `n` at `i` with a fresh uniform answer appended there. This is PolyFun's fork
against a cut supply (`PFunctor.Supply.sq_measureFold_le_measureFold_forkAt`). -/
theorem sq_prEvent_le_prEvent_seeded_pair (qc : ι → ℕ) (js : List ι) (i : ι) (n : ℕ)
    {α : Type} (main : OracleComp spec α) (p : α → Prop) :
    Pr{let x ← main}[p x] ^ 2 ≤
      Pr{let r ← (do
        let σ ← liftComp (generateSeed spec qc js) spec
        let a ← (simulateQ seededOracle main).run' σ
        let u ← liftComp ($ᵗ spec.Range i) spec
        let b ← (simulateQ seededOracle main).run' ((σ.takeAtIndex i n).addValue i u)
        return (a, b) : OracleComp spec (α × α))}[p r.1 ∧ p r.2] := by
  have _ : ∀ t, Countable (spec.Range t) := fun t =>
    have := UniformAnswerMeasure.finite_range (spec := spec) t; inferInstance
  let _ : MeasurableSpace α := ⊤
  let R : QuerySeed spec → OracleComp spec α := fun σ =>
    (Prod.fst <$> PFunctor.Supply.runOr (P := spec.toPFunctor) main σ : OracleComp spec α)
  let prog : (QuerySeed spec → OracleComp spec α) → OracleComp spec (α × α) := fun K => do
    let σ ← liftComp (generateSeed spec qc js) spec
    let a ← K σ
    let u ← liftComp ($ᵗ spec.Range i) spec
    let b ← K ((σ.takeAtIndex i n).addValue i u)
    return (a, b)
  have hK : (fun σ : QuerySeed spec => (simulateQ spec.seededOracle main).run' σ) = R :=
    funext fun σ => run'_simulateQ_seededOracle main σ
  have hfork : 𝒟[prog R] = 𝒟[(PFunctor.Supply.forkAt (P := spec.toPFunctor)
      (seedPositions qc js) main i n : OracleComp spec (α × α))] := by
    refine (evalDist_liftComp_generateSeed_bind qc js _).trans ?_
    refine evalDist_bind_congr _ _ _ fun σ => evalDist_bind_congr _ _ _ fun a => ?_
    exact evalDist_liftComp_uniformSample_bind i _
  change Pr{let x ← main}[p x] ^ 2 ≤
    Pr{let r ← prog fun σ => (simulateQ seededOracle main).run' σ}[p r.1 ∧ p r.2]
  rw [hK, prEvent_eq_evalDist main p measurable_from_top,
    prEvent_eq_evalDist (prog R) (fun r : α × α => p r.1 ∧ p r.2)
      ((measurable_from_top.comp measurable_fst).and (measurable_from_top.comp measurable_snd)),
    hfork]
  let _ : ∀ t, MeasurableSpace (spec.toPFunctor.B t) := fun _ => ⊤
  have _ : ∀ t, MeasurableSingletonClass (spec.toPFunctor.B t) := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ t, Countable (spec.toPFunctor.B t) := ‹_›
  exact PFunctor.Supply.sq_measureFold_le_measureFold_forkAt AnswerMeasure.toMeasure
    (seedPositions qc js) main i n (S := {x : α | p x}) MeasurableSpace.measurableSet_top

/-- The square step `hsq` inside `le_prEvent_seededFork`, as an instance. -/
example [∀ i, DecidableEq (spec.Range i)] {α : Type} (main : OracleComp spec α) (qb : ι → ℕ)
    (js : List ι) (i : ι) (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Pr{let x ← main}[cf x = some s] ^ 2 ≤
      Pr{let r ← (do
        let σ ← liftComp (generateSeed spec qb js) spec
        let a ← (simulateQ seededOracle main).run' σ
        let u ← liftComp ($ᵗ spec.Range i) spec
        let b ← (simulateQ seededOracle main).run' ((σ.takeAtIndex i s).addValue i u)
        return (a, b))}[cf r.1 = some s ∧ cf r.2 = some s] :=
  sq_prEvent_le_prEvent_seeded_pair qb js i s main fun x => cf x = some s

end Generate

end SeededPositions
