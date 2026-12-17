/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.QueryTracking.CachingOracle

/-!
# Stateful handler equations

The `pvcgen_runs` set relates logged runs to the programs they run and a random oracle
to a table sampled in advance. The caching equations apply after splitting on equality of keys.
-/

public section

set_option experimental.vcgen true

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal

namespace VCVioTest.ProgramLogic.HandlerRuns

/-! ## Whole runs -/

/-- Logging leaves every expectation of the output unchanged. -/
example {ι : Type} {spec : OracleSpec ι} [spec.AnswerMeasure] {α : Type}
    (oa : OracleComp spec α) (f : α → ℝ≥0∞) :
    wp (simulateQ spec.loggingOracle oa).run (fun z => f z.1) = wp oa f := by
  simp [pvcgen_runs, wp_eval, pvcgen_finish]

/-- A lazy random oracle started from a cache `c` answers as `c` where `c` has an answer and as a
uniform table elsewhere. -/
example {D R : Type} [DecidableEq D] [Finite D] [SampleableType R] [SampleableType (D → R)]
    {α : Type} (oa : OracleComp (D →ₒ R) α) (c : (D →ₒ R).QueryCache) (p : α → Prop) :
    Pr{let x ← (simulateQ randomOracle oa).run' c}[p x] =
      Pr{let g ← $ᵗ (D → R)}[p (evalWithAnswerFn (QueryImpl.ofFn (tableExtending c g)) oa)] := by
  simp only [pvcgen_runs]

/-! ## Splitting on two queries -/

/-- The caching oracle answers a repeated query from its cache, whatever is asked in between. -/
example {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} [spec.AnswerMeasure] (t t' : ι) :
    Pr{let z ← (simulateQ spec.cachingOracle
      (do let u ← query (spec := spec) t; let _ ← query (spec := spec) t'
          let w ← query (spec := spec) t; pure (u, w))).run' ∅}[z.1 = z.2] = 1 := by
  rcases eq_or_ne t' t with h | h
  · subst h
    simp [wp_eval, pvcgen_finish]
  · have h' := Ne.symm h
    simp_all [wp_eval, pvcgen_finish]

/-- Queries at pairs, neither of which is a variable. -/
example {D R : Type} [DecidableEq D] [SampleableType R] (m m' : D) (r r' : ℕ) :
    Pr{let z ← (simulateQ (D × ℕ →ₒ R).randomOracle
      (do let u ← query (spec := D × ℕ →ₒ R) (m, r); let _ ← query (spec := D × ℕ →ₒ R) (m', r')
          let w ← query (spec := D × ℕ →ₒ R) (m, r); pure (u, w))).run' ∅}[z.1 = z.2] = 1 := by
  generalize (m', r') = t
  rcases eq_or_ne t (m, r) with h | h
  · subst h
    simp [wp_eval, pvcgen_finish]
  · have h' := Ne.symm h
    simp_all [wp_eval, pvcgen_finish]

end VCVioTest.ProgramLogic.HandlerRuns
