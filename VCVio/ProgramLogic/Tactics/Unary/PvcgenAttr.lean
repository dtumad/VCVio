/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Tactic.Attr.Register

/-!
# Simp sets for oracle computations

Use these sets independently with `simp` or `simp only`. The generic sets `wp_goal`, `wp_norm`
and `wp_eval` come from PolyFun. The oracle-specific sets let proofs select an order of
evaluation or rewrite only one kind of program. Keep `wp_to_prEvent` separate from
`wp_eval`, as the two directions can undo one another.
-/

public section

/-- Simulations of lifted programs by a sum of handlers. -/
register_simp_attr pvcgen_simp

/-- Event complements and equality in distribution. -/
register_simp_attr pvcgen_events

/-- Optional results as expectations, with failure contributing zero. -/
register_simp_attr pvcgen_optionT

/-- Triples as inequalities on expectations. -/
register_simp_attr pvcgen_triple

/-- Bounds on a weakest precondition, with maps folded into the postcondition. -/
register_simp_attr pvcgen_bridge

/-- Event, pure, bind and map equations, leaving primitives opaque. -/
register_simp_attr pvcgen_structure

/-- Finite averages for uniform queries and draws. -/
register_simp_attr pvcgen_uniform

/-- Exact equations for oracle computations before finite-average simplification. -/
register_simp_attr pvcgen_wp

/-- Equations for logged programs and lazy random oracles. -/
register_simp_attr pvcgen_runs

/-- Query and simulation equations for simplifying the underlying programs. -/
register_simp_attr pvcgen_programs

/-- Indicator, finite sum, filter and reindexing rules for probability calculations. -/
register_simp_attr pvcgen_finish

/-- Read expectations and triples with indicator postconditions as events. -/
register_simp_attr wp_to_prEvent
