/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics.Unary.Evaluation
public import PolyFunTactic

/-!
# Verification conditions for oracle computations

`PolyFunTactic` provides `pvcgen`. The oracle rules in
`VCVio.ProgramLogic.Tactics.Unary.Evaluation` also work with core `vcgen` and `simp`
without this import. Open `OracleComp.Lower.Pointwise` for pointwise specifications.
-/
