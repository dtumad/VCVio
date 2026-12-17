# Generating conditions and evaluating probabilities

`import VCVio.ProgramLogic.Tactics.Unary.Pvcgen` now re-exports PolyFun's generator.
Acknowledge core's experimental tactic with `set_option experimental.vcgen true` in the
proof file. A successful call may leave obligations. Use `pvcgen?` to get the actual
rewrite and core script. Add `+errorOnMissingSpec` to diagnose missing specifications.

| Previous call | Caller edit |
|---|---|
| `pvcgen` on an opaque support goal | `pvcgen <;> grind` |
| `pvcgen compute` on an event equality | `simp [wp_eval, pvcgen_finish]` |
| `pvcgen programs` | `simp only [pvcgen_programs]` |
| `pvcgen pointwise` | `open scoped OracleComp.Lower.Pointwise in pvcgen lower` |
| `pvcgen [h]` with a probability identity | `simp [wp_eval, h]` |
| `pvcgen` relying on loop inference | `pvcgen invariants · I` with the invariant `I` |

The command passes bracketed specifications and core options to `vcgen`.
Give calculation lemmas to `simp` and supply the intermediate postcondition of a bind
with `pvcgen using cut`. For explicit calculations, importing
`VCVio.ProgramLogic.Tactics.Unary.Evaluation` suffices. The existing named simp sets
remain available. For example, `simp only [pvcgen_runs]` exposes a logged run.

A probability-one event uses the lower expectation reading. To prove a statement about
every possible output, start from a support bound or use the appropriate losslessness
theorem to justify changing the goal.
