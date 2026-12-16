/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.NotationCore
public import VCVio.ProgramLogic.Unary.HandlerRuns
public import VCVio.ProgramLogic.Unary.WP.LowerSpecs
public import VCVio.ProgramLogic.Unary.WP.NecessarySpecs
public import VCVio.ProgramLogic.Unary.WP.Run
public import ToMathlib.Tactic.Simproc.ReindexSum
public import VCVio.ProgramLogic.Tactics.Unary.PvcgenAttr
public import VCVio.OracleComp.SimSemantics.Append.Core
public meta import VCVio.ProgramLogic.Tactics.Common.Core
public meta import VCVio.ProgramLogic.Tactics.Common.Suggestions
public import PolyFunTactic

/-!
# `pvcgen`

`PolyFunTactic` provides the syntax, support specifications and interface to core `vcgen`.
This elaborator adds probability goals and oracle-specific equations. On an oracle triple
it runs core in the given reading and leaves any unfinished verification conditions.
On support goals it uses the necessary reading. For a probability-one goal it first tries
the equivalence with support under uniform answers, then a pointwise proof. A lower bound can
use the lower reading. Exact evaluation handles comparisons and other quantitative goals.

* `pvcgen [h, foo, ← bar]` passes the lemmas to normalization, core and the finish.
  `pvcgen inv I` supplies a loop invariant. `pvcgen using cut` splits a bind at `cut`.
* `pvcgen?` suggests a replay when all goals close. Select a route with `pvcgen support`,
  `pvcgen triple`, `pvcgen pointwise`, `pvcgen lower`, `pvcgen compute` or `pvcgen programs`.
* Register local equations with `attribute [local pvcgen_simp]`. The finishing `simp` uses
  this set alongside the default rules. Remove a member with `attribute [-pvcgen_simp]`.

See `docs/agents/program-logic.md` for examples and the bridges between readings.
-/

/-! ## Simp sets -/

/- `simulateQ (impl₁ + impl₂)` of a lifted program is a simulation by one summand. The lemmas are
not `@[simp]`, because they change a normal form that other proofs rely on. -/
attribute [pvcgen_simp] QueryImpl.simulateQ_add_liftM_left QueryImpl.simulateQ_add_liftM_right

/- The laws of events that `pvcgen` applies before routing. -/
attribute [pvcgen_events] OracleComp.prEvent_not_eq_one_sub
  OracleComp.ProgramLogic.evalDistEq_iff_forall_wp_eq
attribute [pvcgen_events ←] prEvent_eq_evalDist_map

/- The event of an `OptionT` program as an expectation, stepped through the transformer down to
the `OracleComp` programs it runs, where an optional result contributes the indicator of
`o.elim False p`. -/
attribute [pvcgen_optionT] OracleComp.ProgramLogic.prEvent_OptionT_eq_wp
  OracleComp.Lower.wp_OptionT_bind OracleComp.Lower.wp_OptionT_pure
  OracleComp.Lower.wp_OptionT_failure OracleComp.Lower.wp_OptionT_map
  OracleComp.Lower.wp_OptionT_monadLift OracleComp.Lower.wp_OptionT_lift
  OracleComp.Lower.wp_OptionT_liftM OracleComp.Lower.wp_OptionT_mk
attribute [pvcgen_optionT ←] OracleComp.ProgramLogic.propInd_option_elim

attribute [pvcgen_triple] OracleComp.ProgramLogic.Triple Std.WP.Triple.iff Lean.Order.rel_eq_le

attribute [pvcgen_bridge] OracleComp.ProgramLogic.Triple Std.WP.Triple.iff ExactWPMonad.wp_map

attribute [pvcgen_structure] OracleComp.ProgramLogic.prEvent_eq_wp ExactWPMonad.wp_pure
  ExactWPMonad.wp_bind ExactWPMonad.wp_map Function.comp_def

attribute [pvcgen_uniform] OracleComp.ProgramLogic.wp_query_uniform
  OracleComp.ProgramLogic.wp_HasQuery_query_uniform OracleComp.ProgramLogic.wp_uniformFin

attribute [pvcgen_wp] OracleComp.ProgramLogic.prEvent_eq_wp ExactWPMonad.wp_pure
  ExactWPMonad.wp_bind ExactWPMonad.wp_map ExactWPMonad.wp_ite ExactWPMonad.wp_dite
  OracleComp.ProgramLogic.wp_replicate_zero OracleComp.ProgramLogic.wp_replicate_succ
  OracleComp.ProgramLogic.wp_list_mapM_nil OracleComp.ProgramLogic.wp_list_mapM_cons
  OracleComp.ProgramLogic.wp_list_foldlM_nil OracleComp.ProgramLogic.wp_list_foldlM_cons
  OracleComp.Lower.wp_uniformSample_eq_tsum OracleComp.ProgramLogic.wp_query
  OracleComp.ProgramLogic.wp_HasQuery_query OracleComp.ProgramLogic.wp_liftM_query
  OracleComp.ProgramLogic.wp_monadLift_query OracleComp.ProgramLogic.wp_simulateQ_eq
  OracleComp.ProgramLogic.wp_simulateQ_run'_eq OracleComp.ProgramLogic.wp_liftComp
  Function.comp_def OracleComp.ProgramLogic.propInd_and OracleComp.ProgramLogic.wp_add
  OracleComp.ProgramLogic.wp_mul_const OracleComp.ProgramLogic.wp_const_mul
  OracleComp.ProgramLogic.wp_const

attribute [pvcgen_runs] loggingOracle.map_fst_run_simulateQ OracleComp.ProgramLogic.prEvent_eq_wp
  ExactWPMonad.wp_pure ExactWPMonad.wp_bind ExactWPMonad.wp_map Function.comp_def
  OracleComp.ProgramLogic.wp_run_simulateQ_loggingOracle
  OracleComp.ProgramLogic.wp_simulateQ_randomOracle_run'_eq_tableExtending
  OracleComp.tableExtending_empty

attribute [pvcgen_programs] StateT.run'_eq HasQuery.instOfMonadLift_query simulateQ_query
  OracleQuery.input_query OracleQuery.cont_query LawfulFunctor.id_map

attribute [pvcgen_finish] OracleComp.ProgramLogic.propInd_eq_ite tsum_bool
  Nat.card_eq_fintype_card Finset.filter_eq' tsum_fintype Finset.sum_ite_eq Finset.sum_ite_eq'
  Finset.filter_insert Finset.filter_singleton pow_succ one_div Fin.is_le

attribute [pvcgen_finish ↓] reindexSum reindexTsum

/- The laws that read what `pvcgen` leaves as events. A bind is reassembled before its
continuation is read, so that nested expectations become the event of one program. -/
attribute [wp_to_prEvent] OracleComp.ProgramLogic.wp_punit_eq_wp
  OracleComp.ProgramLogic.wp_mul_const OracleComp.ProgramLogic.wp_const_mul
  OracleComp.ProgramLogic.triple_propInd_iff_le_prEvent
  OracleComp.ProgramLogic.triple_propInd_iff_prEvent_eq_one
  OracleComp.ProgramLogic.triple_propInd_self_iff_le_prEvent
  OracleComp.ProgramLogic.triple_propInd_self_iff_prEvent_eq_one
attribute [wp_to_prEvent ←] OracleComp.ProgramLogic.prEvent_eq_wp_propInd
  OracleComp.ProgramLogic.prEvent_eq_wp_indicator OracleComp.ProgramLogic.propInd_option_elim
attribute [wp_to_prEvent ↓ ←] ExactWPMonad.wp_bind

public meta section

open Lean Elab Tactic Meta

namespace OracleComp.ProgramLogic.Pvcgen

/-- The routes of `pvcgen`. -/
inductive Route where
  | support
  | triple
  | pointwise
  | lower
  | compute
  | programs
  deriving BEq, Inhabited

/-- The routes selectable by keyword. -/
def Route.all : List Route := [.support, .triple, .pointwise, .lower, .compute, .programs]

/-- The keyword that selects a route. -/
def Route.keyword : Route → String
  | .support => "support"
  | .triple => "triple"
  | .pointwise => "pointwise"
  | .lower => "lower"
  | .compute => "compute"
  | .programs => "programs"

/-- Whether a route passes a loop invariant to core `vcgen`. -/
def Route.takesInvariant : Route → Bool
  | .triple | .pointwise | .lower => true
  | .support | .compute | .programs => false

/-- The arguments of `pvcgen [...]`, as written: `simpLemma`, `simpErase` and `simpStar` syntax, in
the conventions of `simp [...]` and core `vcgen [...]`. -/
abbrev Args := Array Syntax

/-- The `simp` or `simp_all` call `stx` with the arguments `args` appended to its own. -/
def withArgs (args : Args) (stx : TSyntax `tactic) : TSyntax `tactic :=
  if args.isEmpty then stx else setSimpParams stx (getSimpParams stx ++ args)

/-- Whether the main goal or one of its hypotheses mentions `OptionT`. -/
def mentionsOptionT : TacticM Bool := do
  let some g := (← getGoals).head? | return false
  g.withContext do
    let has (e : Expr) : MetaM Bool := return (← instantiateMVars e).containsConst (· == ``OptionT)
    if ← has (← g.getType) then return true
    (← getLCtx).anyM fun d => if d.isImplementationDetail then pure false else has d.type

/-- The events of `OptionT` programs read as expectations and stepped through the transformer by
the simp set `pvcgen_optionT`, when the goal or a hypothesis mentions `OptionT`. Its laws match
every event, and every expectation of a bind, until unification rejects the monad. -/
def stepOptionT : TacticM Unit := do
  if ← mentionsOptionT then
    evalTactic (← `(tactic| try simp only [pvcgen_optionT] at *))

/-- Laws of events used before routing, registered in the simp sets `pvcgen_events` and
`pvcgen_optionT`: `1 = Pr{…}[…]` is `Pr{…}[…] = 1`, complements are differences, an equality in
distribution is an equality of every expectation, the event of an `OptionT` program is an
expectation over the programs it runs, and the mass `𝒟[p <$> oa] {True}` is the event
`Pr{let x ← oa}[p x]`. -/
def events : TacticM Unit := do
  evalTactic (← `(tactic| (
    try rw [@eq_comm ENNReal 1]
    try simp -zetaHave only [pvcgen_events] at *)))
  stepOptionT
  evalTactic (← `(tactic| try intro _))

/-- The hypotheses of the main goal that the arguments `args` name. -/
def argHyps (args : Args) : TacticM (Array FVarId) := withMainContext do
  let lctx ← getLCtx
  return args.filterMap fun a =>
    if a.getKind != ``Lean.Parser.Tactic.simpLemma || !a[2].isIdent then none
    else (lctx.findFromUserName? a[2].getId).map (·.fvarId)

/-- The goal and the hypotheses rewritten with the arguments `args` and the laws of events, as by
`simp only [pvcgen_events, ...] at *` followed by `stepOptionT`, so that an event an argument
exposes is lowered too; erasures only act in the other steps. A hypothesis among the arguments
rewrites the others but is not rewritten itself: `simp only [h] at *` would make it `True`, and a
triple `h` would no longer be a specification for core `vcgen`. An argument that does not
elaborate is an error here, before any route runs. -/
def normalize (args : Args) : TacticM Unit := do
  let lemmas := args.filter (·.getKind != ``Lean.Parser.Tactic.simpErase)
  if lemmas.isEmpty then return
  let stx := withArgs lemmas (← `(tactic| simp -failIfUnchanged -zetaHave only [pvcgen_events]))
  withoutRecover <| withMainContext do
    let { ctx, simprocs, dischargeWrapper, .. } ← mkSimpContext stx (eraseLocal := false)
    let own ← argHyps lemmas
    let g ← getMainGoal
    let hyps := (← g.getNondepPropHyps).filter (!own.contains ·)
    let (result?, _) ← dischargeWrapper.with fun discharge? =>
      simpGoal g ctx simprocs discharge? (fvarIdsToSimp := hyps)
    replaceMainGoal <| match result? with
      | none => []
      | some (_, g) => [g]
  stepOptionT

/-- Core `vcgen` under the lower reading, with the pointwise rules when `pointwise` holds, with
the loop invariant `inv?` when one is given, and with the arguments `args`. -/
def core (pointwise : Bool) (inv? : Option Term) (args : Args) : TacticM (TSyntax `tactic) := do
  let vc ← PolyFun.Pvcgen.core args inv? false
  let vc ← `(tactic| (set_option experimental.vcgen true in $vc:tactic))
  if pointwise then
    `(tactic| (open scoped OracleComp.Lower OracleComp.Lower.Pointwise in $vc:tactic))
  else
    `(tactic| (open scoped OracleComp.Lower in $vc:tactic))

/-- A triple about the run of a state or reader transformer becomes a triple about the
transformer program at its initial state. -/
def bridge : TacticM (TSyntax `tactic) := `(tactic| (
  open scoped OracleComp.Lower in
  try (simp only [pvcgen_bridge]
       first | rw [StateT.wp_run_eq] | rw [ReaderT.wp_run_eq])))

/-- An event of probability one as a core triple. -/
def oneTriple : TacticM (TSyntax `tactic) :=
  `(tactic| rw [← OracleComp.ProgramLogic.triple_propInd_self_iff_prEvent_eq_one])

/-- A lower bound on an event as a core triple. -/
def lowerTriple : TacticM (TSyntax `tactic) :=
  `(tactic| rw [← OracleComp.ProgramLogic.triple_propInd_self_iff_le_prEvent])

/-- An event of probability one, or a lower bound on an event, as a core triple. -/
def eventTriple : TacticM (TSyntax `tactic) := do
  `(tactic| first | $(← oneTriple):tactic | $(← lowerTriple):tactic)

/-- Events as expectations and triples as bounds on them, evaluated by the exact `wp` equations.
The structural equations run first, so that the finite averages of uniform draws apply before the
integral forms. -/
def compute : TacticM (TSyntax `tactic) := `(tactic| (
  try simp only [pvcgen_triple] at *
  try simp only [pvcgen_structure] at *
  try simp only [pvcgen_uniform] at *
  try simp only [pvcgen_wp] at *))

/-- Whole runs of the standard handlers rewritten into the programs they run: the output of a
logged run is the program (`loggingOracle.map_fst_run_simulateQ`, and
`wp_run_simulateQ_loggingOracle` for expectations), and a lazy random oracle is a uniform table
sampled up front (`wp_simulateQ_randomOracle_run'_eq_tableExtending`). An event goes to an
expectation in the same pass, after the program equations have rewritten the program it observes.
The pass fails when it rewrites nothing. -/
def runs : TacticM (TSyntax `tactic) := `(tactic| simp only [pvcgen_runs] at *)

/-- A comparison of expectations of one program as a comparison of postconditions on its
support; a sum of expectations of one program is first one expectation. -/
def compare : TacticM (TSyntax `tactic) := `(tactic| (
  try simp only [← OracleComp.ProgramLogic.wp_add]
  first
  | (apply OracleComp.ProgramLogic.wp_mono_of_support; intro _ _)
  | (apply OracleComp.ProgramLogic.wp_le_const_of_support; intro _ _)))

/-- Indicators compared pointwise, by cases on each event, with the arguments `args`. -/
def cases (args : Args) : TacticM (TSyntax `tactic) := do
  let simpAll := withArgs args (← `(tactic| simp_all [pvcgen_simp]))
  `(tactic| (
    classical
    simp only [OracleComp.ProgramLogic.propInd_eq_ite] at *
    first | (split_ifs <;> $simpAll:tactic) | $simpAll:tactic))

/-- Queries and simulations in their normal form, for the default simp set. -/
def programs : TacticM (TSyntax `tactic) := `(tactic| simp only [pvcgen_programs] at *)

/-! ## Goal shape

Each route begins with a step whose applicability can be read off the goal: core `vcgen` needs a
triple or a `wp` bound, the lowerings of events rewrite an occurrence of `prEvent`, the run
bridges rewrite `StateT.run` or `ReaderT.run`, and the handler runs rewrite a `simulateQ`.
`pvcgen` checks these before it runs the step, to skip inapplicable steps. -/

/-- Whether core `vcgen` accepts the main goal. `vcgen` reads the program type off the goal after
unfolding reducible constants, and rejects a goal that is not a triple, a `wp` application or a
`⊑` bound on one (`Lean.Elab.Tactic.VCGen.inferProgType?`), but only after it has prepared the
goal for `grind`, which is costly on a large goal. PolyFun uses core's check; the *SymM Stability
Note* of `docs/agents/program-logic.md` says what to watch at a toolchain bump. -/
def vcgenApplies : TacticM Bool := PolyFun.Pvcgen.applies

/-- Whether the target of the main goal mentions one of the constants `names`, as it stands or
after unfolding reducible constants, the transparency at which `rw` matches. -/
def targetMentions (names : Array Name) : TacticM Bool := withMainContext do
  let mentions (e : Expr) := (e.find? fun e => e.isConst && names.contains e.constName!).isSome
  let target ← instantiateMVars (← getMainTarget)
  if mentions target then return true
  return mentions (← Sym.unfoldReducible target)

/-- Whether the main goal is a lower bound `r ≤ e` whose bound `r` is itself an expectation or the
probability of an event: a comparison of two expectations, which the `compute` route compares
pointwise. -/
def comparesExpectations : TacticM Bool := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let_expr LE.le _ _ lhs _ := target | return false
  return (lhs.find? fun e => e.isConstOf ``prEvent || e.isConstOf ``Std.WP.wp ||
    e.isConstOf ``OracleComp.ProgramLogic.wp).isSome

/-! ## Attempts -/

/-- How a step ended: it closed every goal, left goals in the given state, or stopped at the
recursion limit, which `simp_all` reaches on hypotheses that rewrite into each other. -/
inductive Outcome where
  | closed
  | left (s : Tactic.SavedState)
  | recursionLimit

/-- Run `tac` on the main goal and report how it ended. A failure counts as leaving the goal as it
was; any runtime error other than the recursion limit, such as the heartbeat limit, is
rethrown. `tac` runs without error recovery, as an alternative of `first` does, so that an error
fails the attempt instead of admitting a goal. The info trees of the attempt are discarded, as
core's `try?` discards those of the tactics it tries. -/
def attempt (tac : TacticM Unit) : TacticM Outcome := do
  let s ← saveState
  tryCatchRuntimeEx
    (do
      withoutRecover tac
      if (← getGoals).isEmpty then return .closed
      let left ← saveState
      s.restore (restoreInfo := true)
      return .left left)
    fun ex => do
      if ex.isRuntime && !ex.isMaxRecDepth then throw ex
      s.restore (restoreInfo := true)
      return if ex.isMaxRecDepth then .recursionLimit else .left s

/-- Run `tac` on the main goal and keep the result only if it closes the goal. -/
def closes (tac : TacticM Unit) : TacticM Bool := do
  match ← attempt tac with
  | .closed => return true
  | _ => return false

/-! ## Finishing

Each route ends by finishing the goals it leaves. A goal that is logic over support statements, in
which every program is the argument of `support` and is not a bind, a return, a map, a sequence or
a conditional, goes to `grind` first: such a goal asks for first-order reasoning over facts about
opaque programs, which `grind` does with the `@[grind]` support lemmas and the hypotheses. Every
other goal, and a goal that `grind` does not close, goes to `simp`, which evaluates what is left
of its programs with the default simp set and closes the arithmetic of expectations: first without
the hypotheses, keeping its progress, then with them. A goal that `simp` leaves with a conditional
on a free condition, and with no expectation, event, sum or extended nonnegative real, is split on
it last. -/

/-- Heads of programs that the finishing `simp` still evaluates. -/
def evaluableHeads : Array Name := #[``Bind.bind, ``Pure.pure, ``Functor.map, ``Seq.seq,
  ``SeqLeft.seqLeft, ``SeqRight.seqRight, ``ite, ``dite]

/-- Whether the program `p` is one that the finishing `simp` still evaluates: a bind, a return, a
map, a sequence, a conditional or a `match`. -/
def isEvaluable (env : Environment) (p : Expr) : Bool :=
  let p := p.headBeta.consumeMData
  evaluableHeads.any p.isAppOf || p.isLet ||
    match p.getAppFn with
    | .const n _ => Meta.isMatcherCore env n
    | _ => false

/-- The program `p` when `e` is its support, `support p`. -/
def supportProgram? (e : Expr) : Option Expr :=
  if e.isAppOf ``MonadAttach.support && e.getAppNumArgs ≥ 4 then some (e.getArg! 3) else none

/-- Whether `e` mentions the support of a program that the finishing `simp` still evaluates. -/
def hasEvaluableSupport (env : Environment) (e : Expr) : Bool :=
  (e.find? fun s => (supportProgram? s).any (isEvaluable env)).isSome

/-- Constants of programs and of their runs. -/
def programConsts : Array Name := evaluableHeads ++ #[``simulateQ, ``StateT.run, ``StateT.run',
  ``OptionT.run, ``OptionT.mk, ``ReaderT.run]

/-- Constants of expectations, events, sums and extended nonnegative reals. -/
def numericConsts : Array Name := #[``Std.WP.wp, ``OracleComp.ProgramLogic.wp, ``prEvent, ``tsum,
  ``Finset.sum, ``ENNReal]

/-- Whether the main goal is logic over support statements: a proposition about the support of
programs, with no expectation, event, sum or extended nonnegative real, in which every program is
the argument of `support` and is not one that the finishing `simp` still evaluates, and with no
hypothesis about the support of such a program. -/
def supportLogic : TacticM Bool := withMainContext do
  let env ← getEnv
  let target ← instantiateMVars (← getMainTarget)
  unless ← isProp target do return false
  unless (target.find? (supportProgram? · |>.isSome)).isSome do return false
  if (target.find? fun e => e.isConst && numericConsts.contains e.constName!).isSome then
    return false
  if hasEvaluableSupport env target then return false
  let outside := target.replace fun e =>
    if (supportProgram? e).isSome then some (mkConst ``True) else none
  if (outside.find? fun e => e.isConst && programConsts.contains e.constName!).isSome then
    return false
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if hasEvaluableSupport env (← instantiateMVars decl.type) then return false
  return true

/-- The steps that every finish begins with: order notation, and independent draws swapped when
that closes the goal. -/
def finishPrep : TacticM (TSyntax `tactic) := `(tactic| (
  all_goals try simp only [Lean.Order.rel_eq_le] at *
  all_goals try (rw [OracleComp.ProgramLogic.wp_bind_bind_swap]; done)))

/-- Whether a hypothesis says that a type is empty, as `IsEmpty α` or `¬Nonempty α`. -/
def assumesEmpty : TacticM Bool := withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let t := (← instantiateMVars decl.type).consumeMData
    if t.isAppOfArity ``IsEmpty 1 then return true
    if let some p := t.not? then
      if p.consumeMData.isAppOfArity ``Nonempty 1 then return true
  return false

/-- The finishing `simp` on the goal alone: the default simp set with the indicators, finite sums,
filters of explicit finite sets and reindexings of `pvcgen_finish`, without the hypotheses, with
the arguments `args`. Unless `empty`, the default set's `IsEmpty.forall_iff` and
`IsEmpty.exists_iff` are left out: each try synthesizes `IsEmpty α`, and on a type with no such
instance the search fails slowly. `empty` is for a goal with a hypothesis that a type is empty
(`assumesEmpty`), where they remove its quantifiers. Unless `zetaHave`, each `have` in the goal
stays. -/
def finishSimpGoal (args : Args) (empty : Bool) (zetaHave : Bool := true) :
    TacticM (TSyntax `tactic) := do
  let simp ← match empty, zetaHave with
    | true, true => `(tactic| simp [pvcgen_simp, pvcgen_finish, add_comm])
    | false, true =>
        `(tactic| simp [pvcgen_simp, pvcgen_finish, add_comm, -IsEmpty.forall_iff,
          -IsEmpty.exists_iff])
    | true, false => `(tactic| simp -zetaHave [pvcgen_simp, pvcgen_finish, add_comm])
    | false, false =>
        `(tactic| simp -zetaHave [pvcgen_simp, pvcgen_finish, add_comm, -IsEmpty.forall_iff,
          -IsEmpty.exists_iff])
  return withArgs args simp

/-- The finishing `simp`: first on the goal alone, keeping its progress (`finishSimpGoal`), then
with the hypotheses, and last the quotients of a number by itself, each with the arguments
`args`. `empty` is as for `finishSimpGoal`. -/
def finishSimp (args : Args) (empty : Bool) : TacticM (TSyntax `tactic) := do
  let simp ← finishSimpGoal args empty
  let simpAll ← if empty then `(tactic| simp_all [pvcgen_simp, pvcgen_finish])
    else `(tactic| simp_all [pvcgen_simp, pvcgen_finish, -IsEmpty.forall_iff, -IsEmpty.exists_iff])
  let simpAll := withArgs args simpAll
  let simpDiv := withArgs args
    (← `(tactic| simp_all [pvcgen_simp, ENNReal.div_self, ENNReal.mul_inv_cancel]))
  `(tactic| (
    all_goals try (classical $simp:tactic)
    all_goals try (classical $simpAll:tactic)
    all_goals try ($simpDiv:tactic; done)))

/-- Whether the main goal mentions no expectation, event, sum or extended nonnegative real, and has
a conditional that `split_ifs` splits: one whose condition mentions no bound variable. A
conditional on a free condition, such as `if b = true then n else 0` for a coin `b` whose value a
program returns, is no conditional of the program, so core `vcgen` leaves it in a verification
condition, and no `simp` lemma splits it. An indicator `𝟙⟦p⟧` is such a conditional too, but the
finishing `simp` has already decided it where the hypotheses decide `p`. -/
def splitsConditional : TacticM Bool := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if (target.find? fun e => e.isConst && numericConsts.contains e.constName!).isSome then
    return false
  return (target.find? fun e =>
    (e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5) && !(e.getArg! 1).hasLooseBVars).isSome

/-- The goal split on its conditionals (`split_ifs`), each case closed by the finishing `simp_all`
with the arguments `args`, and with `IsEmpty.forall_iff` and `IsEmpty.exists_iff` unless
`empty`, as in `finishSimp`. -/
def finishSplit (args : Args) (empty : Bool) : TacticM (TSyntax `tactic) := do
  let simpAll ← if empty then `(tactic| simp_all [pvcgen_simp, pvcgen_finish])
    else `(tactic| simp_all [pvcgen_simp, pvcgen_finish, -IsEmpty.forall_iff, -IsEmpty.exists_iff])
  let simpAll := withArgs args simpAll
  `(tactic| (classical split_ifs <;> $simpAll:tactic))

/-- Finish every goal: `grind` on logic over support statements (`supportLogic`), and the finishing
`simp` (`finishSimp`) with the arguments `args` on the other goals and on those that `grind` does
not close; a goal that `simp` leaves with a conditional on a free condition (`splitsConditional`)
is split on it, and the split is kept when `simp_all` closes every case (`finishSplit`). A sum is
reindexed along a bijection in its body (`reindexSum`, `reindexTsum`), so that the average of
`post (m ^^^ x)` over a uniform `x` is the average of `post x`. A filter of an explicit finite set
is evaluated element by element (`Finset.filter_insert`), so that the count
`{x ∈ {true, false} | p x}.card` of a `Bool` draw, the default simp set's form of its average, is
a number once each `p x` is decided. -/
def finish (args : Args) : TacticM Unit := do
  evalTactic (← finishPrep)
  let mut remaining : Array MVarId := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    if ← supportLogic then
      if ← closes (evalTactic (← `(tactic| grind))) then continue
    let empty ← assumesEmpty
    evalTactic (← finishSimp args empty)
    for g in ← getGoals do
      setGoals [g]
      if ← splitsConditional then
        if ← closes (evalTactic (← finishSplit args empty)) then continue
      remaining := remaining.push g
  setGoals remaining.toList

/-- The output that `h` is a support hypothesis about: `x` in `x ∈ support oa`,
`x ∈ finSupport oa` or `CanReturn oa x`. -/
def supportHypOutput? (h : Expr) : Option Expr :=
  if h.isAppOf ``MonadAttach.CanReturn then some h.appArg! else
    match_expr h with
    | Membership.mem _ _ _ s x =>
        if s.isAppOf ``MonadAttach.support || s.isAppOf ``HasEvalFinset.finSupport then some x
        else none
    | _ => none

/-- Whether the main goal is a support goal: `∀ x ∈ support oa, p x`, `∀ x ∈ finSupport oa, p x`,
`∀ x, CanReturn oa x → p x`, `AllOutputs p oa` or `support oa ⊆ s`. Each is the necessary
`wp oa p ⊥` by definition. Once the events step has introduced `x`, the goal is
`x ∈ support oa → p x` or `CanReturn oa x → p x`, and `x` is reverted. -/
def prepareSupport : TacticM Bool := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.isAppOf ``MonadAttach.AllOutputs then return true
  if let some (_, _, s, _) := target.app4? ``HasSubset.Subset then
    return s.isAppOf ``MonadAttach.support
  let .forallE _ dom body _ := target | return false
  if let some x := supportHypOutput? dom then
    let .fvar x := x | return false
    let (_, g) ← (← getMainGoal).revert #[x] (preserveOrder := true)
    replaceMainGoal [g]
    return true
  let .forallE _ hyp _ _ := body | return false
  return (supportHypOutput? hyp).isSome

/-! ## Routes -/

/-- Core `vcgen` on the main goal, as `core pointwise inv?`; fails at once on a goal that `vcgen`
rejects. -/
def runCore (pointwise : Bool) (inv? : Option Term) (args : Args) : TacticM Unit := do
  unless ← vcgenApplies do throwError "pvcgen: core vcgen does not apply to this goal"
  evalTactic (← core pointwise inv? args)

/-- Fail unless every goal is closed. -/
def ensureClosed : TacticM Unit := do
  unless (← getUnsolvedGoals).isEmpty do throwError "pvcgen: goals remain"

/-- The run bridges, on a goal that runs a state or reader transformer. -/
def runBridge : TacticM Unit := do
  if ← targetMentions #[``StateT.run, ``ReaderT.run] then evalTactic (← bridge)

/-- The route `r`, other than `support` and `compute`, on the main goal with the loop invariant
`inv?`; fails unless it closes the goal. -/
def runRoute (r : Route) (inv? : Option Term) (args : Args) : TacticM Unit := do
  match r with
  | .triple =>
      runCore false inv? args
  | .pointwise =>
      if ← targetMentions #[``prEvent] then evalTactic (← `(tactic| try $(← eventTriple):tactic))
      runBridge
      runCore true inv? args
  | .lower =>
      evalTactic (← eventTriple)
      runBridge
      runCore false inv? args
  | .support => throwError "pvcgen: the support route runs through `supportRoute`"
  | .compute => throwError "pvcgen: the compute route runs through `computeRoute`"
  | .programs =>
      evalTactic (← programs)
      evalTactic (withArgs args (← `(tactic| simp [pvcgen_simp])))
      ensureClosed
      return
  finish args
  ensureClosed

/-- A bound on every continuation also bounds the event after the draw. Keep the
continuation folded so that a hypothesis about it still matches, even for a uniform draw
whose expectation computes to an average. -/
def continuationBound : TacticM Unit := withMainContext do
  let_expr LE.le _ _ lhs _ := ← instantiateMVars (← getMainTarget) | failure
  guard (lhs.isAppOf ``prEvent)
  evalTactic (← `(tactic| (
    try rw [← map_bind]
    first
    | (apply prEvent_bind_le_of_forall_le; assumption)
    | (apply prEvent_bind_le_of_forall_le_of_support; assumption))))

/-- The `compute` route on the main goal: the goal is evaluated once by the exact equations, and
then either finished by arithmetic or compared pointwise. When neither closes a goal that runs a
handler, its whole runs of standard handlers are rewritten (`runs`), and the result is evaluated
and finished. Returns whether the route closed the goal and, if not, the state that `pvcgen` leaves
when no route closes the goal: the goal evaluated and finished, or only evaluated when the finish
reaches the recursion limit. When the evaluation itself reaches it, there is no such state, and
`pvcgen` leaves the goal as it was. -/
def computeRoute (args : Args) : TacticM (Bool × Option Tactic.SavedState) := do
  let s₀ ← saveState
  if ← closes continuationBound then return (true, none)
  let left? ← match ← attempt (do evalTactic (← compute)) with
    | .closed => return (true, none)
    | .recursionLimit => pure none
    | .left evaluated =>
        evaluated.restore
        match ← attempt (do finish args) with
        | .closed => return (true, none)
        | .recursionLimit => pure (some evaluated)
        | .left finished =>
            evaluated.restore
            if ← closes (do evalTactic (← compare); evalTactic (← cases args); ensureClosed) then
              return (true, none)
            pure (some finished)
  s₀.restore
  if ← targetMentions #[``simulateQ] then
    if ← closes (do
        evalTactic (← runs); evalTactic (← compute); finish args; ensureClosed) then
      return (true, none)
  return (false, left?)

/-- Read support as a necessary `wp`. On a probability-one goal the conversion requires
uniform answers and is kept only if all conditions close. Try `grind` on each condition
before the arithmetic finish, since a shared continuation can assume a disjunction.
For support goals keep any remaining core conditions available to the caller. -/
def supportRoute (args : Args) : TacticM (Bool × Option Tactic.SavedState) := do
  let s₀ ← saveState
  try withoutRecover do
    let event := !(← prepareSupport)
    if event then
      let_expr Eq _ lhs _ := ← instantiateMVars (← getMainTarget) | return (false, none)
      unless lhs.isAppOf ``prEvent do return (false, none)
      evalTactic (← `(tactic| refine (OracleComp.prEvent_eq_one_iff _ _).mpr ?_))
    evalTactic (← `(tactic| try simp -zetaHave only [mem_finSupport_iff_mem_support]))
    evalTactic (← `(tactic| refine (OracleComp.Necessary.wp_iff_forall_support _ _).mp ?_))
    withOptions (fun opts => opts.setBool `experimental.vcgen true) do
      PolyFun.Pvcgen.supportVCs args none
    let mut rest := #[]
    for g in ← getGoals do
      setGoals [g]
      let closed ← closes (evalTactic (← `(tactic| grind))) <||>
        closes (do finish args; ensureClosed)
      unless closed do
        evalTactic (← `(tactic| try dsimp only))
        rest := rest ++ (← getGoals)
    setGoals rest.toList
    if rest.isEmpty then return (true, none)
    let left ← saveState
    s₀.restore (restoreInfo := true)
    return (false, if event then none else some left)
  catch _ =>
    s₀.restore (restoreInfo := true)
    return (false, none)

/-- The finishing `simp` on the goal alone (`finishSimpGoal`), with the arguments `args`, on a
support goal as stated, with its output reverted (`prepareSupport`), so that an output equal to a
value is substituted; fails unless it closes the goal. Here `simp` meets each program before core
`vcgen` unfolds its reducible definitions, so a lemma that evaluates the program applies even when
it needs the folded form, as one does that asks for an instance on a reducible protocol
specification. It keeps each `have`, since the `do` notation binds the code after a conditional
with one, and replacing it by its value copies that code into every branch. -/
def simpAsStated (args : Args) : TacticM Unit := do
  unless ← prepareSupport do throwError "pvcgen: not a support goal"
  evalTactic (← `(tactic|
    classical $(← finishSimpGoal args (← assumesEmpty) (zetaHave := false)):tactic))
  ensureClosed

/-- Run a named route. Quantitative goals keep their original interpretation when a
sufficient pointwise argument fails. -/
def tryRoute (r : Route) (inv? : Option Term) (args : Args) :
    TacticM (Option String × Option Tactic.SavedState) := do
  let (closed, left?) ← match r with
    | .support => supportRoute args
    | .compute => computeRoute args
    | _ => do pure (← closes (runRoute r inv? args), none)
  return (if closed then some s!"pvcgen {r.keyword}" else none, left?)

/-- A core judgment already specifies its interpretation. A loop invariant applies to this
judgment or to the triple obtained from the event. Leave the outstanding conditions visible. -/
def verificationConditions (inv? : Option Term) (args : Args) : TacticM (Option String) := do
  let triple ← vcgenApplies
  let pointwise := !triple && (← getMainTarget).isAppOf ``Eq
  unless triple do
    evalTactic (← eventTriple)
    runBridge
  runCore pointwise inv? args
  finish args
  if !(← getGoals).isEmpty || inv?.isSome then return none
  return some "pvcgen triple"

/-- A lower bound and a certainty claim admit a direct triple proof. Leave comparisons
between expectations to the exact equations. -/
def eventRoute? : TacticM (Option Route) := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  if let some (_, lhs, rhs) := t.app3? ``Eq then
    if lhs.isAppOf ``prEvent && rhs.isAppOf ``OfNat.ofNat then
      if (rhs.getArg! 1).rawNatLit? == some 1 then return some .pointwise
  if let some (_, _, _, rhs) := t.app4? ``LE.le then
    if rhs.isAppOf ``prEvent && !(← comparesExpectations) then return some .lower
  return none

/-- The expectations and triples of indicators in the goals and hypotheses read as events, by the
simp set `wp_to_prEvent`. `pvcgen` applies it only to the goals it leaves: its routes lower events
by the reverse laws. -/
def toPrEvent : TacticM Unit := do
  evalTactic (← `(tactic| all_goals try simp only [wp_to_prEvent] at *))

/-- Check only the head and arity of the first call in a bind. A simp equation may need
its arguments simplified before it matches. Core can step primitive queries directly. -/
def startsWithSimpRule (target : Expr) : MetaM Bool := do
  let .forallE _ hyp _ _ := target | return false
  let_expr Membership.mem _ _ _ s _ := hyp | return false
  let some p := supportProgram? s | return false
  unless p.isAppOfArity ``Bind.bind 6 do return false
  let call := p.getArg! 4
  let .const name _ := call.getAppFn | return false
  if call.isAppOf ``HasQuery.query || call.isAppOf ``OracleSpec.query then return false
  let rules ← getSimpTheorems
  return rules.post.root.contains (.const name call.getAppNumArgs)

/-- Dispatch on the statement. Keep core conditions for triples and support, and read
residual quantitative goals as events. A requested route has to close the goal for replay. -/
def runOnMain (route? : Option Route) (inv? : Option Term) (args : Args) :
    TacticM (Option String) := do
  events
  normalize args
  if (← getGoals).isEmpty then return some "pvcgen"
  match route? with
  | some r =>
      if inv?.isSome && !r.takesInvariant then
        throwError "pvcgen {r.keyword}: this route takes no loop invariant"
      let (some text, _) ← tryRoute r inv? args
        | throwError "pvcgen {r.keyword}: this route does not close the goal"
      return some text
  | none =>
      if inv?.isSome || (← vcgenApplies) then return ← verificationConditions inv? args
      let event? ← eventRoute?
      let early ← startsWithSimpRule (← getMainTarget)
      if event? == some .pointwise || (← prepareSupport) then
        if early then
          if ← closes (simpAsStated args) then return some "pvcgen compute"
        let (text?, left?) ← tryRoute .support none args
        if text?.isSome then return text?
        if let some left := left? then
          unless early do
            if ← closes (simpAsStated args) then return some "pvcgen compute"
          left.restore
          return none
      if let some event := event? then
        if let (some text, _) ← tryRoute event none args then return some text
      let (text?, left?) ← tryRoute .compute none args
      if text?.isSome then return text?
      if ← targetMentions #[``simulateQ] then
        if let (some text, _) ← tryRoute .programs none args then return some text
      if let some left := left? then left.restore
      toPrEvent
      return none

/-- `pvcgen` on every goal, one at a time. Returns the replay text for each goal, if a route
closed it. -/
def run (route? : Option Route) (inv? : Option Term) (args : Args) :
    TacticM (Array (Option String)) := do
  let mut remaining : Array MVarId := #[]
  let mut texts := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    texts := texts.push (← runOnMain route? inv? args)
    remaining := remaining ++ (← getGoals)
  setGoals remaining.toList
  return texts

/-- The keyword of a route, from the syntax that selects it. -/
partial def firstAtom : Syntax → Option String
  | .atom _ v => some v
  | .node _ _ args => args.findSome? firstAtom
  | _ => none

/-- The route that a keyword selects. -/
def Route.ofKeyword? (s : String) : Option Route :=
  Route.all.find? (·.keyword == s)

/-- The arguments in the optional `[...]` node `stx` of `pvcgen`, and their text. -/
def argsOf (stx : Syntax) : Args × String :=
  if stx.getNumArgs == 0 then (#[], "") else
    (PolyFun.Pvcgen.arguments stx, ((stx[0].unsetTrailing.reprint.getD "").trimAscii).toString)

/-- The replay text `text` of a route, `pvcgen r …`, with the arguments `argsText` after the
route. -/
def textWithArgs (argsText text : String) : String :=
  if argsText.isEmpty then text else
    match text.splitOn " " with
    | "pvcgen" :: r :: rest => " ".intercalate ("pvcgen" :: r :: argsText :: rest)
    | _ => text ++ " " ++ argsText

end OracleComp.ProgramLogic.Pvcgen

/-- Use the pointwise lower-bound specifications for every draw. -/
syntax &"pointwise" : pvcgenRoute
/-- Turn a lower bound on an event into a triple. -/
syntax &"lower" : pvcgenRoute
/-- Evaluate expectations by the exact equations. -/
syntax &"compute" : pvcgenRoute
/-- Normalize queries and simulations. -/
syntax &"programs" : pvcgenRoute

namespace OracleComp.ProgramLogic.Pvcgen

/-- Dispatch generic support and triple goals to PolyFun, including through reducible aliases. -/
def checkOracleGoal : TacticM Unit := do
  let t ← instantiateMVars (← getMainTarget)
  unless t.containsConst (fun n => n == ``MonadAttach.support || n == ``MonadAttach.AllOutputs ||
      n == ``MonadAttach.CanReturn) do
    unless ← vcgenApplies do return
  unless ← targetMentions #[``OracleComp, ``ProbComp, ``OracleSpec, ``OracleSpec.query,
      ``OracleComp.ProgramLogic.Triple, ``OracleComp.ProgramLogic.wp, ``prEvent, ``simulateQ] do
    throwUnsupportedSyntax

/-- Elaborate `pvcgen`, `pvcgen r`, `pvcgen inv I` and `pvcgen r inv I`, each with optional
arguments. -/
@[tactic pvcgen] def evalPvcgen : Tactic := fun stx => do
  checkOracleGoal
  let route? ← if stx[1].getNumArgs == 0 then pure none else
    match (firstAtom stx[1]).bind Route.ofKeyword? with
    | some route => pure (some route)
    | none => throwErrorAt stx[1] "pvcgen: unknown route"
  let (args, _) := argsOf stx[2]
  let inv? : Option Term := if stx[3].getNumArgs < 2 then none else some ⟨stx[3][1]⟩
  discard <| run route? inv? args

/-- Elaborate `pvcgen using cut`, with optional arguments. -/
@[tactic pvcgenUsing] def evalPvcgenUsing : Tactic := fun stx => do
  checkOracleGoal
  let (args, _) := argsOf stx[1]
  let cut : Term := ⟨stx[3]⟩
  events
  normalize args
  let ev ← eventTriple
  evalTactic (← `(tactic|
    ((try $ev:tactic); refine Std.WP.Triple.bind _ _ $cut ?_ ?_)))
  discard <| run none none args

/-- Elaborate `pvcgen?`, with optional arguments. -/
@[tactic pvcgenQuestion] def evalPvcgenQuestion : Tactic := fun stx => do
  checkOracleGoal
  let (args, argsText) := argsOf stx[1]
  let texts ← run none none args
  if texts.isEmpty || texts.any Option.isNone then
    logInfo "pvcgen?: no route closes every goal"
    return
  let lines := texts.filterMap id |>.map (textWithArgs argsText)
  let suggestion := if lines.size == 1 then lines[0]!
    else String.intercalate "\n" (lines.toList.map ("· " ++ ·))
  addTryThisTextSuggestion (← getRef) suggestion

end OracleComp.ProgramLogic.Pvcgen

end
