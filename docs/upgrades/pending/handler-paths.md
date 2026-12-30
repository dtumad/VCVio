# Deterministic runs use PolyFun paths

`OracleComp.transcript` and `OracleComp.stepsToHalt` traverse the program directly.
Use `transcript_eq_trace` and `stepsToHalt_eq_length` to relate the results to the PolyFun path.
After `open PFunctor.FreeM`, use the following edits in a proof about a deterministic
handler `h` and a program `oa`.

| Former expression in `OracleComp` | Current expression |
|---|---|
| `runProgram h oa` | `(evalSystem h α).iterate oa (stepsToHalt h oa)` |
| `runProgram_eq h oa` | `iterate_evalSystem_eq_simulate h oa` |
| `handlerPath h oa` | `Path.ofHandler h oa` |
| `logOfPath oa r` | `(Path.trace oa r).toList` |
| `rw [output_handlerPath]` | `rw [output_ofHandler]` then close the comparison with `evalWithAnswerFn` by `rfl` |
| `logOfPath_handlerPath h oa` | `(transcript_eq_trace h oa).symm` |

`runAlong hs H oa` uses the path selected by `H` on the program mapped along the
inclusion lens. Use `outputAlong_runAlong` for its result. The `pure` and `queryBind`
equations for `transcript` and `stepsToHalt` keep their names.
