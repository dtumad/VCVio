# How much work belongs in the generator?

Review the equations first. The same set of 81 VCVio examples takes about half the
elaboration work with explicit proofs, even though those proofs take 31 more lines.
That makes the library changes useful on their own. Keep the optional command for cases
where choosing the right interpretation matters, particularly support through a transformer.
Changing the meaning of an existing command deserves a separate decision.

## What changed in the comparison

The 2026-12-16 and 2026-12-17 checks used the revisions linked here.
The [previous run](pvcgen-integration.md) used the initial Lean 4.37 upgrade heads.
The [compatible VCVio branch](https://github.com/dtumad/VCVio/commit/131185118)
combines the upgrade at `907f00858` with main at `17fee88ae`. It includes the shorter
protocol and mask proofs. The existing driver now closes 58 examples with one bare call,
up from 55. The [port](https://github.com/dtumad/VCVio/commit/13dcd4436) keeps the
same 81 statement texts, including the same order within each tier.

| Task | Examples | Old bare calls | Still one line | Proof lines before → after | Declaration heartbeats before → after |
|---|---:|---:|---:|---:|---:|
| Structure | 15 | 13 | 10 | 17 → 27 | 15,201 → 7,980 |
| One sample | 12 | 12 | 10 | 12 → 14 | 6,720 → 4,121 |
| Expectation | 11 | 11 | 9 | 11 → 13 | 7,788 → 1,830 |
| Calculation | 5 | 1 | 0 | 25 → 27 | 4,169 → 3,423 |
| Stateful oracle | 7 | 6 | 5 | 7 → 10 | 29,777 → 9,113 |
| Game hop | 4 | 4 | 1 | 4 → 7 | 4,458 → 1,400 |
| Protocol | 14 | 6 | 5 | 31 → 28 | 9,197 → 8,552 |
| Independence | 13 | 5 | 1 | 71 → 83 | 21,127 → 10,341 |
| Total | 81 | 58 | 41 | 178 → 209 | 98,437 → 46,760 |

“Still one line” counts only former bare `pvcgen` proofs. Of those 58, 36 now use one
line starting with `simp`. The 17 longer replacements take two to four lines. The largest
is a case split on the equality of cache keys. Protocol 3 and 4 deliberately expose how
verification handles opaque stages. Their costs rise from 478 to 2,036 and 208 to 1,414.
Use the direct support proof when the extra automation buys little.

The [individual scripts and costs](pvcgen-review/north-star.csv) include every loss.
Lines count nonblank proof-body source lines, including nested continuations and local
scopes. Tests of rejection and line comments are excluded. Heartbeats use
`#count_heartbeats` on each whole declaration with the negative controls removed.
The totals reflect changes in proof strategy as well as frontend cost.

## What a bare call buys

The [optional PolyFun frontend](https://github.com/dtumad/PolyFun/commit/6d401012)
and its expansion agree on acceptance, goal counts and hashes of printed residuals for
every input. A matching printout checks what the user sees. It cannot establish definitional
equality of the proof states. The combined experiment tries evaluation when generation
throws an error, including a missing specification. It can hide the reason for failure.

| Corpus | Inputs | Generator accepted | Closed | Plain simp | With wp_eval | With finishing rules | Generator cost over replay |
|---|---:|---:|---:|---:|---:|---:|---:|
| [PolyFun](pvcgen-review/polyfun.csv) | 17 | 17 | 1 | 0 | 0 | 0 | 4.22% |
| [VCVio](pvcgen-review/vcvio.csv) | 81 | 28 | 5 | 17 | 23 | 28 | 1.33% |
| [ArkLib](pvcgen-review/ark.csv) | 36 | 5 | 0 | 12 | 14 | 18 | 2.64% |

These are separate attempts on the same input. The last three closure columns use
`simp`, `simp [wp_eval]` and `simp [wp_eval, pvcgen_finish]`. PolyFun uses `wp_norm`
for the last column. In VCVio, direct preparation with `simp only [wp_goal]` and
`vcgen -errorOnMissingSpec` closes the same five structure goals as the frontend.
The generator followed by `simp [wp_norm]` closes 12. The combined fallback closes 10.

The final column compares the sum of raw heartbeats on accepted calls with the sum for
their expansions, prepared before timing. Each corpus is below the 10% target in one
fixed-order run. Failures have no cost observation. Small samples, especially ArkLib,
give little evidence about new programs.

## ArkLib

The [proposal](https://github.com/Verified-zkEVM/ArkLib/pull/1710) at `760dfae56c`
contains 35 rewrites in 30 files. One `all_goals` site gives two inputs. The
[rehearsal](https://github.com/dtumad/ArkLib/commit/536452781) uses the Lean 4.37 upgrade
at `89f9c5a9a`. The probes keep the preliminary steps of the proposal. A candidate
counts as a working replacement only after its full file compiles.

Of 18 successful replacements, 16 are in the rehearsal. Ten use the default simp set at
the final step, two add `wp_eval` and four also use `pvcgen_finish`. Two other successes
cost too much for small savings. The acceptance equivalence in `Interactive/Security/Soundness`
rose from 293 to 3,688 heartbeats and the concatenation lemma in `Fri/Spec/BadEvents`
from 358 to 1,280. Both original proofs remain. The other 17 sites had no direct finish
among the three simplification attempts.

The 16 retained rewrites save 98 proof lines across 14 files. Total declaration cost
rises from 13,978 to 18,759 heartbeats. The two Hachi proofs each save 14 lines and
drop a local transparency override. They account for 1,974 of the additional heartbeats.
The existing Fiat–Shamir test is separate from the 35 proposals. It keeps a one-line
proof, changes its import and falls from 1,824 to 1,617 heartbeats.

The [candidate ledger](pvcgen-review/ark-proofs.csv) lists site ordinals, decisions,
measurements for complete candidates and the existing consumer. File times in seconds
are repeated for multiple rows in a file. They come from single source-copy runs under
concurrent load and should not be read as a build benchmark. The measurements used the
compatible VCVio pin. All ten default simplifications built with the original dependency
at `907f00858`. A separate build against `13dcd4436` passed on all 30 files from the
proposal with the selected replacements and on the existing consumer, with warnings
treated as errors. The trial merge of ArkLib main `08dd9464a` into the upgrade changes
none of these inputs, but triggers warnings in unrelated duplex-sponge modules on 4.37.

## Validation

The four separate PolyFun changes and the three VCVio changes passed
`./scripts/validate.sh --lint --test --axioms`. The optional VCVio FFI and ACVP checks
were outside these runs. The [ArkLib branch](https://github.com/dtumad/ArkLib/commit/536452781)
passed `./scripts/validate.sh --axioms` with the native dependencies of its VCVio pin.
The final library and test warning budgets passed. The separate Hachi and Plonk runtime
scripts still emit numeric-projection warnings, and the VCVio C wrappers emit warnings
about unused return values. These files are unchanged by the proof edits.

## Reproduction

Use the [integration instructions](pvcgen-integration.md#reproduction) with PolyFun
`6d401012`, VCVio `13dcd4436` and ArkLib `89f9c5a9a`. Keep a clean ArkLib base when
merging the proposal into temporary sources. For the compatible comparison use VCVio
`131185118` with PolyFun `e249917f`. The command port pins PolyFun `157cd46d`,
which includes the run equations. The branches use stock Lean 4.37.

Set `study`, `before` and `after` to absolute checkout paths and `work` to an empty
output directory. In both VCVio trees first build `VCVioTest.ProgramLogic.NorthStar`.

```sh
(cd "$before" && lake env python3 "$study/scripts/benchmark-pvcgen.py" complete) > "$work/old.csv"
(cd "$after" && lake env python3 "$study/scripts/benchmark-pvcgen.py" complete) > "$work/new.csv"
python3 "$study/scripts/compare_north_star.py" "$before" "$after" \
  "$work/old.csv" "$work/new.csv" > "$work/north-star.csv"
cd "$study/docs/reading/pvcgen-review"
python3 "$study/scripts/summarize_integration.py" polyfun.csv vcvio.csv ark.csv
```
