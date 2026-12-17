# Expectation and transformer readings

PolyFun now provides `ExpectationWP.Lower`, `StateT.wp_run_eq` and `ReaderT.wp_run_eq`.
Their names and scopes stay the same. Existing imports of
`VCVio.ProgramLogic.Unary.WP.Measure` and `VCVio.ProgramLogic.Unary.WP.Run` re-export them.

A caller using only the generic equations can import `PolyFun.Control.Do.Expectation`
and `PolyFun.Control.Do.Run` directly. Keep the VCVio measure import for oracle semantics.
