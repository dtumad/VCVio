/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Do.Run

/-!
# Runs of transformers

`StateT.wp_run_eq` and `ReaderT.wp_run_eq` expose the transformer program in a bound
on the weakest precondition of its run. The equations apply to every interpretation.
-/
