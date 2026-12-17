/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.EvalDist.Defs.Measure.Core
public import PolyFun.Control.Do.Expectation

/-!
# Expectation weakest preconditions for measure semantics

The measure evaluator supplies the expectation algebra. The construction and its lower
bound rules live in `ExpectationWP` and apply to any lawful measure evaluation.
-/
