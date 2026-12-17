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
public import PolyFun.Control.Do.Normalization

/-!
# Oracle rules for verification and exact evaluation

Use `simp only [wp_goal]` to express certainty or a lower bound as a triple and then
`vcgen` in the desired reading. For an exact comparison, `simp only [wp_eval]`
evaluates both sides. Finite averages take precedence over integral equations.
The remaining sets let a proof select a smaller collection or reverse the bridge.
-/

attribute [wp_goal ←] OracleComp.ProgramLogic.triple_propInd_self_iff_prEvent_eq_one
  OracleComp.ProgramLogic.triple_propInd_self_iff_le_prEvent

attribute [wp_eval high] OracleComp.ProgramLogic.wp_query_uniform
  OracleComp.ProgramLogic.wp_HasQuery_query_uniform OracleComp.ProgramLogic.wp_uniformFin

attribute [wp_eval] OracleComp.ProgramLogic.prEvent_eq_wp
  OracleComp.ProgramLogic.Triple Std.WP.Triple.iff Lean.Order.rel_eq_le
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

/-! ## Simp sets -/

/- `simulateQ (impl₁ + impl₂)` of a lifted program is a simulation by one summand. The lemmas are
not `@[simp]`, because they change a normal form that other proofs rely on. -/
attribute [pvcgen_simp] QueryImpl.simulateQ_add_liftM_left QueryImpl.simulateQ_add_liftM_right

/- Event complements, uniform products and distributional equality. -/
attribute [pvcgen_events] OracleComp.prEvent_not_eq_one_sub
  SampleableType.prEvent_uniformSample_prod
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
