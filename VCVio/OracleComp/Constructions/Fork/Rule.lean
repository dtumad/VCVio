/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cursor.Stopping
public import ToCslib.Data.PFunctor.Free.Basic
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.EvalDist.AnswerMeasure

/-!
# Forking an oracle computation at a stopping rule

A stopping rule on `main : OracleComp spec α` is a function on the cursors of its query tree. It
says, at each prefix of a run, whether the run stops there. The fork
`OracleComp.forkPair main stop observe` runs `main` to the first prefix at which `stop` holds,
then runs what is left twice, each run with its own answers, and returns both outputs passed
through `observe`. A run on which the rule never holds reaches its output, and the fork returns
that output twice.

`OracleComp.prEvent_sq_le_forkPair` is the forking inequality for every rule: the square of the
probability that the observed output of `main` satisfies `p` is at most the probability that
both observed outputs of the fork do. It has no hypothesis that an accepting run reaches the
stopping point. The rule `PFunctor.FreeM.Cursor.atCall i n` stops before the `n`-th query with
input `i`.

`OracleComp.prEvent_head_eq_withPath` is the law of the answer at the stopping point: a run of a
computation that starts with `query i` repeats a given first answer with the probability of that
answer.

## Main definitions

* `OracleComp.takeUntil`: run `main` to the first cursor at which a rule holds.
* `OracleComp.forkPair`: run `main` to the stopping point, run what is left twice and observe
  both outputs.

## Main statements

* `OracleComp.prEvent_sq_le_forkPair`: the forking inequality for every stopping rule.
* `OracleComp.evalDist_map_head_withPath`, `OracleComp.prEvent_head_eq_withPath`: the first
  answer of a run of a computation that starts with `query i` is distributed as a fresh answer.
-/

public section

open OracleSpec ENNReal MeasureTheory

namespace PFunctor.FreeM

universe uA uB v

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-- The first answers of the runs of a program that starts with a request: make the request and
return its answer after running what follows. -/
theorem map_fst_withPath_liftBind (a : P.A) (next : P.B a → FreeM P α) :
    FreeM.map (fun q : Path (FreeM.liftBind a next) => q.1) (withPath (FreeM.liftBind a next)) =
      FreeM.liftBind a fun b => FreeM.map (fun _ => b) (withPath (next b)) := by
  rw [withPath_liftBind, FreeM.map_liftBind]
  exact congrArg (FreeM.liftBind a) (funext fun b => FreeM.map_map _ _ _)

end PFunctor.FreeM

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {α β : Type}

/-- Run `main` to the first cursor at which `stop` holds, or to its end. This is
`PFunctor.FreeM.takeUntil` as an `OracleComp`. -/
@[expose, reducible]
def takeUntil (main : OracleComp spec α) (stop : PFunctor.FreeM.Cursor main → Bool) :
    OracleComp spec (PFunctor.FreeM.Cursor main) :=
  ofFreeM (PFunctor.FreeM.takeUntil (toFreeM main) stop)

/-- Run `main` to the stopping point, run what is left twice, and observe both outputs. -/
@[expose] def forkPair (main : OracleComp spec α) (stop : PFunctor.FreeM.Cursor main → Bool)
    (observe : α → β) : OracleComp spec (β × β) := do
  let c ← takeUntil main stop
  let a ← ofFreeM c.residual
  let b ← ofFreeM c.residual
  return (observe a, observe b)

/-- The forking inequality for every stopping rule: the square of the probability that the
observed output of `main` satisfies `p` is at most the probability that both observed outputs
of the fork do. -/
theorem prEvent_sq_le_forkPair [AnswerMeasure spec] (main : OracleComp spec α)
    (stop : PFunctor.FreeM.Cursor main → Bool) (observe : α → β) (p : β → Prop) :
    Pr{let output ← main}[p (observe output)] ^ 2 ≤
      Pr{let pair ← forkPair main stop observe}[p pair.1 ∧ p pair.2] := by
  have hmain : observe <$> main =
      takeUntil main stop >>= fun c => observe <$> ofFreeM c.residual := by
    rw [← map_bind]
    exact congrArg (observe <$> ·) (PFunctor.FreeM.takeUntil_bind_residual main stop).symm
  rw [← prEvent_map main observe p, hmain]
  refine (prEvent_bind_sq_le_bind_pair _ _ p).trans_eq ?_
  simp only [forkPair, map_bind, bind_pure_comp, Functor.map_map, bind_map_left]

/-- The forking inequality at the `n`-th query with input `i`, for an observation that may
reject. It takes no hypothesis on the runs that make fewer queries: on such a run the fork
returns the run's observed output twice. -/
theorem prEvent_sq_le_forkPair_atCall [DecidableEq ι] [AnswerMeasure spec]
    (main : OracleComp spec α) (i : ι) (n : ℕ) (observe : α → Option β) (value : β) :
    Pr{let output ← main}[observe output = some value] ^ 2 ≤
      Pr{let pair ← forkPair main
          (PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor) i n) observe}[
        pair.1 = some value ∧ pair.2 = some value] :=
  prEvent_sq_le_forkPair main _ observe (· = some value)

/-- The first answer of a run of a computation that starts with `query i` is distributed as a
fresh answer to `query i`. -/
theorem evalDist_map_head_withPath [AnswerMeasure spec] (i : ι)
    (rest : spec.Range i → OracleComp spec α) {_ : MeasurableSpace (spec.Range i)} :
    𝒟[(fun q : PFunctor.FreeM.Path (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest) ↦ q.1)
        <$> ofFreeM (PFunctor.FreeM.withPath
          (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest))] =
      @Measure.trim _ _ ⊤ (AnswerMeasure.toMeasure (spec := spec) i) le_top := by
  have h : ((fun q : PFunctor.FreeM.Path
        (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest) ↦ q.1) <$>
        ofFreeM (PFunctor.FreeM.withPath
          (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest)) :
        OracleComp spec (spec.Range i)) =
      (liftM (OracleSpec.query i) : OracleComp spec (spec.Range i)) >>= fun answer ↦
        (fun _ ↦ answer) <$> ofFreeM (PFunctor.FreeM.withPath (toFreeM (rest answer))) :=
    PFunctor.FreeM.map_fst_withPath_liftBind (P := spec.toPFunctor) i rest
  rw [h]
  calc
    _ = 𝒟[(liftM (OracleSpec.query i) : OracleComp spec (spec.Range i)) >>=
        fun answer ↦ pure answer] := by
      apply evalDist_bind_congr
      intro answer
      simp only [OracleComp.evalDist_map_const, evalDist_pure]
    _ = _ := by
      simpa only [bind_pure] using evalDist_liftM_query (spec := spec) i

/-- Given a first answer `a`, a second run of a computation that starts with `query i` repeats
it with the probability of `a`. -/
theorem prEvent_head_eq_withPath [AnswerMeasure spec] (i : ι)
    (rest : spec.Range i → OracleComp spec α) (a : spec.Range i) :
    Pr{let q ← ofFreeM (PFunctor.FreeM.withPath
        (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest))}[a = q.1] =
      AnswerMeasure.toMeasure (spec := spec) i {a} := by
  let : MeasurableSpace (spec.Range i) := ⊤
  rw [← prEvent_map _ (fun q : PFunctor.FreeM.Path
      (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest) ↦ q.1) (fun b ↦ a = b),
    prEvent_eq_evalDist_of_discrete, evalDist_map_head_withPath, MeasureTheory.trim_eq_self]
  congr 1
  ext answer
  simp [eq_comm]

end OracleComp
