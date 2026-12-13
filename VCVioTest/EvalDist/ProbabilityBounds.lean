/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.Constructions.Fork.Rule
public import ToMathlib.Probability.Kernel.Quadratic

/-!
# Event probability bounds

These checks run without a discrete probability backend. At an abstract monad in any universe
they check the conditional-square and selector-partition bounds, and that event maps and
independent conjunctions normalize with `simp` and `grind`. The answer at the start of a run has
the query's answer measure, and the forking inequality holds at every stopping rule; neither
needs a measurable structure on paths or main outputs.
-/

public section

open MeasureTheory ProbabilityTheory OracleSpec

run_cmd do
  let env ← Lean.getEnv
  if env.contains `PMF then
    throwError "probability bounds unexpectedly import PMF"

-- The `Pr{…}[…]` notation prints its delimiter on the first line (`Pr{let `), keeps a multiline
-- event's line break and the doubled-brace form, and parses across lines. This fails if its
-- pretty-printer or parser changes.
run_cmd do
  let one ←`(Pr{let x ← (pure 1 : Option Nat)}[x = 1])
  let many ← `(Pr{let x ← (pure 1 : Option Nat); let y ← pure (x + 1)}[y = 2])
  let spaced ← `(Pr{ let x ← (pure 1 : Option Nat)}[x = 1])
  for stx in #[one, many, spaced] do
    let fmt ← Lean.Elab.Command.liftCoreM (Lean.PrettyPrinter.ppTerm stx)
    unless fmt.pretty.startsWith "Pr{let " do
      throwError "unexpected event delimiter formatting: {fmt}"
  let .ok multiline := Lean.Parser.runParserCategory (← Lean.getEnv) `term
      "Pr{\n  let x ← (pure 1 : Option Nat)}[x = 1]"
    | throwError "multiline probability notation did not parse"
  let fmt ← Lean.Elab.Command.liftCoreM (Lean.PrettyPrinter.ppTerm ⟨multiline⟩)
  unless fmt.pretty.startsWith "Pr{\n" do
    throwError "unexpected multiline event formatting: {fmt}"
  let braced ← `(Pr{{let x ← (pure 1 : Option Nat)}}[x = 1])
  let fmt ← Lean.Elab.Command.liftCoreM (Lean.PrettyPrinter.ppTerm braced)
  unless fmt.pretty.startsWith "Pr{{" do
    throwError "unexpected braced event formatting: {fmt}"

namespace VCVioTest.ProbabilityBounds

universe v

-- At any `m : Type → Type v`, event maps and independent conjunctions close by `simp` and `grind`,
-- which fails if the map rule or `prEvent_bind_bind_and` leaves those sets. The conditional-square
-- and selector-partition bounds hold at a free universe, which fails if either signature collapses
-- to `Type → Type`. The `grw` example is the only check that rewriting with `prEvent_mono` works
-- at an abstract monad.
section monad

variable {m : Type → Type v} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β γ : Type}

example (mx : m α) (f : α → β) (p : β → Prop) :
    Pr{let y ← f <$> mx}[p y] = Pr{let x ← mx}[p (f x)] := by simp

example (mx : m α) (my : m β) (p : α → Prop) (q : β → Prop) :
    Pr{let x ← mx; let y ← my}[p x ∧ q y] =
      Pr{let x ← mx}[p x] * Pr{let y ← my}[q y] := by simp

example (mx : m α) (my : m β) (p : α → Prop) (q : β → Prop) {bound : ENNReal}
    (h : Pr{let x ← mx}[p x] * Pr{let y ← my}[q y] ≤ bound) :
    Pr{let x ← mx; let y ← my}[p x ∧ q y] ≤ bound := by grind

example (source : m α) (f : α → m β) (p : β → Prop) :
    Pr{let y ← source >>= f}[p y] ^ 2 ≤
      Pr{let x ← source; let a ← f x; let b ← f x}[p a ∧ p b] :=
  prEvent_bind_sq_le_bind_pair source f p

example (mx : m α) (p q : α → Prop) (hpq : ∀ x, p x → q x) {bound : ENNReal}
    (h : Pr{let x ← mx}[q x] ≤ bound) : Pr{let x ← mx}[p x] ≤ bound := by
  grw [prEvent_mono mx p q hpq, h]

example [Fintype γ] (mx : m (Option α)) (select : α → Option γ) :
    ∑ k : γ, Pr{let r ← mx}[r.map select = some (some k)] ≤ Pr{let r ← mx}[r.isSome] :=
  sum_prEvent_option_map_eq_some_le_isSome mx select

end monad

-- The only check that the conditional-square bound `Kernel.comp_apply_sq_le_prod_comp_apply`
-- applies to a subprobability measure and a bare kernel, with no monad around them.
example {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsSFiniteKernel κ] (μ : Measure α) [IsSubprobabilityMeasure μ]
    {s : Set β} (hs : MeasurableSet s) :
    ((κ ∘ₘ μ) s) ^ 2 ≤ ((κ ×ₖ κ) ∘ₘ μ) (s ×ˢ s) :=
  Kernel.comp_apply_sq_le_prod_comp_apply κ μ hs

-- At any spec with an `AnswerMeasure`, the first answer of a run of a computation that starts
-- with `query i` has the query's answer measure, and a second run repeats a given first answer
-- with the mass of that answer. The forking inequality holds at every stopping rule, with no
-- hypothesis on the runs that end before the rule holds.
section fork

variable {ι : Type} {spec : OracleSpec ι} {α : Type} [AnswerMeasure spec]

example (i : ι) (rest : spec.Range i → OracleComp spec α)
    {_ : MeasurableSpace (spec.Range i)} :
    𝒟[(fun q : PFunctor.FreeM.Path (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest) ↦ q.1)
        <$> OracleComp.ofFreeM (PFunctor.FreeM.withPath
          (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest))] =
      @Measure.trim _ _ ⊤ (AnswerMeasure.toMeasure (spec := spec) i) le_top :=
  OracleComp.evalDist_map_head_withPath i rest

example (i : ι) (rest : spec.Range i → OracleComp spec α) (a : spec.Range i) {bound : ENNReal}
    (h : AnswerMeasure.toMeasure (spec := spec) i {a} ≤ bound) :
    Pr{let q ← OracleComp.ofFreeM (PFunctor.FreeM.withPath
        (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest))}[a = q.1] ≤ bound :=
  (OracleComp.prEvent_head_eq_withPath i rest a).trans_le h

example [DecidableEq ι] (main : OracleComp spec α) (i : ι) (n : ℕ) (accept : α → Prop) :
    Pr{let x ← main}[accept x] ^ 2 ≤
      Pr{let pair ← OracleComp.forkPair main
          (PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor) i n) id}[
        accept pair.1 ∧ accept pair.2] :=
  OracleComp.prEvent_sq_le_forkPair main _ id accept

end fork

end VCVioTest.ProbabilityBounds
