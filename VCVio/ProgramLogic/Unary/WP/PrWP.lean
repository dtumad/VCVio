/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# Event probabilities as weakest preconditions

`ExpectationSemantics m` designates one expectation reading of a monad `m`: an ordered algebra
that sends `mx : m ℝ≥0∞` to a value in `ℝ≥0∞` and gives every computation mass at most one.
Under it the probability of an event is a weakest precondition,
`prWP mx = wp mx (fun P => propInd P) ⊥`, so core `vcgen` steps an event with no change of form.
`PrW{…}[…]` writes `prWP` with the syntax of `Pr{…}[…]`.

The scoped readings of `Std.WP` stay scoped, because core's assertion type is an `outParam`. The
class instead holds the one reading that event notation means, so each monad has one instance. For
oracle computations it is the measure algebra of `OracleComp.Lower.instWP`, and `prWP_eq_prEvent`
links the two notations. `ExpectationSemantics.ofEvalDist` builds the same algebra for any monad
with lawful measure semantics (`prWP_ofEvalDist`).

## Main definitions

* `ExpectationSemantics m`: the designated expectation of `m`.
* `ExpectationSemantics.wpMonad m`: its weakest-precondition reading.
* `prWP mx`: the probability that `mx : m Prop` returns a true proposition, as a weakest
  precondition.

## Main statements

* `prWP_ofEvalDist`, `OracleComp.prWP_eq_prEvent`: `prWP` is `prEvent` for the measure algebra.
* `le_prWP_iff_triple`, `prWP_eq_one_iff_triple`: lower bounds and probability one are core
  triples with the indicator as postcondition.
-/

public section

open ENNReal MeasureTheory Std.WP OracleComp.ProgramLogic

universe u v

/-- A designated expectation reading of `m`: the expectation `algebra.μ mx` of `mx : m ℝ≥0∞`,
under which a computation has mass at most one. Event probabilities are its weakest
preconditions (`prWP`). -/
class ExpectationSemantics (m : Type → Type v) [Monad m] where
  /-- The expectation of a computation with values in `ℝ≥0∞`. -/
  algebra : MAlgOrdered m ℝ≥0∞
  /-- A computation has mass at most one. -/
  mass_le_one {α : Type} (x : m α) : algebra.μ (x >>= fun _ => pure 1) ≤ 1

namespace ExpectationSemantics

variable (m : Type → Type v) [Monad m]

/-- The weakest-precondition reading of the designated expectation. -/
noncomputable abbrev wpMonad [LawfulMonad m] [ExpectationSemantics m] :
    WPMonad m ℝ≥0∞ EStack⟨⟩ :=
  @MAlgOrdered.toWPMonad m ℝ≥0∞ _ _ algebra _

/-- The expectation of a monad with lawful measure semantics: the integral against the output
measure. -/
noncomputable abbrev ofEvalDist [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] : ExpectationSemantics m where
  algebra := ExpectationWP.algebra m
  mass_le_one {α} x := by
    let : MeasurableSpace α := ⊤
    exact ExpectationWP.Lower.wp_le_const (post := fun _ => 1) x measurable_const
      (ae_of_all _ fun _ => le_rfl)

end ExpectationSemantics

variable {m : Type → Type v} [Monad m] [LawfulMonad m]

/-- The probability that `mx : m Prop` returns a true proposition: the weakest precondition of its
indicator under the designated expectation. -/
noncomputable abbrev prWP [ExpectationSemantics m] (mx : m Prop) : ℝ≥0∞ :=
  letI := ExpectationSemantics.wpMonad m
  Std.WP.wp mx (fun P => propInd P) Lean.Order.bot

section Notation

open Lean Elab Term Meta

/-- The probability of an event after a `do` sequence, as a weakest precondition: `PrW{…}[…]`
elaborates as `Pr{…}[…]` does and then takes `prWP` of the computation. -/
syntax (name := prWPStx) "PrW{" doSeq "}[" term "]" : term

/-- Elaborate `PrW{…}[…]` through the event notation, then replace `prEvent` by `prWP`. -/
@[term_elab prWPStx] meta def elabPrWP : TermElab := fun stx expected? => do
  let e ← elabTerm (← `(Pr{$(⟨stx[1]⟩)}[$(⟨stx[3]⟩)])) expected?
  let e ← instantiateMVars e
  unless e.isAppOfArity ``prEvent 3 do tryPostpone; throwError "PrW: expected an event"
  mkAppM ``prWP #[e.appArg!]

end Notation

section laws

variable [ExpectationSemantics m]

/-- An event has probability at most one. -/
theorem prWP_le_one (mx : m Prop) : prWP mx ≤ 1 := by
  let := ExpectationSemantics.algebra (m := m)
  exact (MAlgOrdered.μ_bind_pure_mono mx fun P => propInd_le_one P).trans
    (ExpectationSemantics.mass_le_one mx)

/-- A lower bound on an event is a core triple with the indicator as postcondition. -/
theorem le_prWP_iff_triple (r : ℝ≥0∞) (mx : m Prop) :
    r ≤ prWP mx ↔
      letI := ExpectationSemantics.wpMonad m
      Std.WP.Triple mx r (fun P => propInd P) Lean.Order.bot := by
  let := ExpectationSemantics.wpMonad m
  rw [Std.WP.Triple.iff, Lean.Order.rel_eq_le]

/-- An event of probability one is a core triple from `1` with the indicator as postcondition. -/
theorem prWP_eq_one_iff_triple (mx : m Prop) :
    prWP mx = 1 ↔
      letI := ExpectationSemantics.wpMonad m
      Std.WP.Triple mx 1 (fun P => propInd P) Lean.Order.bot := by
  rw [← le_prWP_iff_triple]
  exact ⟨fun h => h.ge, fun h => le_antisymm (prWP_le_one mx) h⟩

end laws

/-- Under lawful measure semantics, the weakest-precondition probability is `prEvent`. -/
theorem prWP_ofEvalDist [EvalDistSemantics m] [LawfulEvalDistSemantics m] (mx : m Prop) :
    @prWP m _ _ (ExpectationSemantics.ofEvalDist m) mx = prEvent mx := by
  open scoped ExpectationWP.Lower in
  change Std.WP.wp mx (fun P => propInd P) Lean.Order.bot = _
  rw [ExpectationWP.Lower.wp_eq_lintegral mx _ Measurable.of_discrete, prEvent_def]
  have hi : (fun P : Prop => propInd P) = ({True} : Set Prop).indicator (fun _ => 1) := by
    funext P
    by_cases hP : P <;> simp [hP, propInd]
  rw [hi, lintegral_indicator_const (measurableSet_singleton True), one_mul]

/-- The designated expectation of oracle computations: the measure algebra of the lower
reading `OracleComp.Lower.instWP`. -/
noncomputable instance OracleComp.instExpectationSemantics {ι : Type u} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec] : ExpectationSemantics (OracleComp spec) :=
  ExpectationSemantics.ofEvalDist _

namespace OracleComp

variable {ι : Type u} {spec : OracleSpec ι} [OracleSpec.AnswerMeasure spec]

/-- For oracle computations the weakest-precondition probability is `prEvent`. -/
theorem prWP_eq_prEvent (mx : OracleComp spec Prop) : prWP mx = prEvent mx :=
  prWP_ofEvalDist mx

/-- The weakest-precondition probability is the lower reading's `wp` of the indicator. -/
theorem prWP_eq_wp (mx : OracleComp spec Prop) : prWP mx = wp mx (fun P => propInd P) :=
  rfl

end OracleComp
