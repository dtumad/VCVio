# Ordered costs on completed paths

`OracleComp.WorstCaseCostBound` and
`PFunctor.FreeM.MeasuredProgram.costAtMost_iff_worstCaseCostBound`
take `[Add ω] [Zero ω] [LE ω]` where they previously took
`[AddCommMonoid ω] [Preorder ω]`. Both bounds still quantify over every completed path.

`WorstCaseCostBound.bind` and `WorstCaseCostBound.simulateQ` use
`[AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]`.
The two monotonicity assumptions let the proofs keep the order of the requests.

The change affects callers that supply instances by position. Drop the `@` and let Lean
infer the instances. Write `WorstCaseCostBound oa cm B`, `h.bind hnext` or
`h.simulateQ route hstep`. The same edit applies to lemmas about these bounds.
A caller with the former commutative instances can keep them.
