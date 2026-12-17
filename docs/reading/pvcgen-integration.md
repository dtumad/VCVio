# Which part of unary verification needs a wrapper?

Use core `vcgen` for triples. For probability calculations the biggest win here was
making the right equations available to ordinary `simp`. Keep the wrapper optional.
It helps most when the input is a universal support statement, especially through a
transformer. It can select the interpretation, open its specifications locally and
preserve join points without making the proof depend on the internals of the interpreter.

The [review comparison](pvcgen-review.md) repeats the experiment after the changes
to the protocol and mask proofs. It lists every replacement, checks the declaration
statements, and measures complete proof costs separately from frontend overhead.

## Three ways to enter a proof

The Lean 4.37 experiment of 2026-12-16 starts from PolyFun `5349a3c8`, VCVio `907f00858` and
ArkLib `89f9c5a9a`. The [earlier comparison](pvcgen-routing.md) used a driver that
tried multiple ways to close a goal. Its 55 unaided proofs out of 81 include work
such as splitting, rewriting hypotheses, comparing expectations and solving arithmetic.
The generator here leaves the user in control of those choices. Replacing that driver
changes existing proof scripts.

1. **Core and library lemmas.** The [PolyFun library](https://github.com/dtumad/PolyFun/commit/6f0721dc)
   supplies the generic measure interpretation and the sets `wp_goal`, `wp_norm` and
   `wp_eval`. In VCVio, `import VCVio.ProgramLogic.Tactics.Unary.Evaluation` supplies
   oracle rules without importing the optional frontend. The two examples in
   [CoreVCGen](https://github.com/dtumad/VCVio/blob/1a5e342a4/VCVioTest/ProgramLogic/CoreVCGen.lean)
   go straight from an event to `simp only [wp_goal]` and `vcgen`, or use
   `simp [wp_eval, pvcgen_finish]` for a coin calculation.
2. **Generation with an explicit finish.** The measured [PolyFun frontend](https://github.com/dtumad/PolyFun/commit/0b6909a5)
   preserves a native triple or WP, selects support rules locally, or uses the event bridge.
   The [VCVio migration](https://github.com/dtumad/VCVio/commit/1a5e342a4) re-exports it.
   `pvcgen?` shows the core script. `until`, `frames`, `invariants`, `simp`, `with`
   and configuration are passed through to core. Use `pvcgen +errorOnMissingSpec` to
   diagnose a stuck step. The default permits residuals. This branch has no VCVio
   elaborator of `pvcgen`.
3. **Combined entry point.** The [alternative macro](https://github.com/dtumad/PolyFun/commit/16d80dbe)
   expands to `first | pvcgen | simp only [wp_eval]`. It tries evaluation only if
   generation fails. It can hide an actual error and pays for the failed attempt.
   A successfully generated residual never triggers evaluation.

The [compatibility checkpoint](https://github.com/dtumad/VCVio/commit/d11d1cf0d)
retains the old syntax and search while importing the generic expectation interpretation.
On the migrated branch, replace `pvcgen compute` with explicit evaluation, select
`OracleComp.Lower.Pointwise` by scope, and use local equations in the appropriate
`simp` call. The old `programs` route, automatic finish and route suggestions are gone.
An event of probability one is expressed as a lower expectation bound, even when
the program can lose mass. A support argument needs its own justification.

## What closed without another proof step?

One bare call on each original goal, without a loop invariant, local hints or an extra
scope chosen per example. The two libraries also compile their complete proofs, with
the hints and finishes chosen by each proof. All 81 VCVio statements are unchanged.

| Call | PolyFun (16) | VCVio (81) | ArkLib (36) |
|---|---:|---:|---:|
| `vcgen` | 1 | 0 | 0 |
| `simp only [wp_goal]` then `vcgen -errorOnMissingSpec` | 0 | 5 | 0 |
| `pvcgen` | 1 | 5 | 0 |
| Combined | 1 | 10 | 1 |
| `pvcgen <;> simp [wp_norm]` | 1 | 12 | 0 |
| `simp` | 0 | 17 | 12 |
| `simp [wp_eval]` | 0 | 23 | 14 |
| `simp [wp_eval, pvcgen_finish]` | — | 28 | 18 |

The VCVio corpus starts mostly at events and comparisons. Core normally expects a WP or
triple there. On the 27 goals where the explicit event bridge and `pvcgen` both
succeeded, the corresponding residual counts and printed goals agreed. All five
outright closures were in the program-structure tier. The combined entry point gained
five closures in the expectation tier. Users working on the coin, filter and counting
examples benefit more from the named arithmetic rules.

PolyFun intentionally exercises proof obligations about opaque outputs, local specs,
an invariant, partial and total readings, resumptions and interaction trees.
Generation succeeded on all 16 inputs and left work on 15. That is useful behavior
when the next step needs an explicit hypothesis. Some successful tactics can also leave a
goal essentially unchanged. The counts measure acceptance and closure separately.

### ArkLib replay

The 35 proposed rewrites in [ArkLib `760dfae56`](https://github.com/dtumad/ArkLib/commit/760dfae56)
touch 30 files. One `all_goals` site has two goals. The harness brings the
proposals forward onto `89f9c5a9a` by three-way file merges and keeps preceding proof
steps, such as unfolding a verifier or exposing an optional event. A probe that leaves
goals is an observation only. No incomplete file counts as a verified simplification.

Replaying the first successful spelling among `simp`, `simp [wp_eval]` and
`simp [wp_eval, pvcgen_finish]` gave 18 replacements in 16 complete files. Of these, 12 needed only
`simp` at the replaced line, two added `wp_eval` and four added `pvcgen_finish` as
well. All 16 source copies compiled with an import of the equation module only where
needed. The generated diff has 38 additions and 147 deletions including the preliminary
steps and comments in the proposal. The 12 plain cases also compiled separately
in 11 files against VCVio `430a7cff5` with no added import. That patch added 24 lines
and removed 106. Both patches passed
`git apply --check`. No ArkLib branch or dependency update is required to inspect them.

## Cost of selecting a judgment

Aggregate tactic heartbeats on paired successful calls, divided by 1000 from Lean's
raw counter. Replay executes the expanded syntax, prepared before timing. Combined
replay uses the same fallback with the first arm expanded. The 10% target applies
separately to each row. A dash in the earlier table marks a VCVio-only set.

| Input | Entry | Accepted | Entry cost | Replay cost | Overhead |
|---|---|---:|---:|---:|---:|
| PolyFun | Split | 16 | 1604.8 | 1524.9 | 5.24% |
| PolyFun | Combined | 16 | 1570.9 | 1536.6 | 2.23% |
| VCVio | Split | 28 | 4304.4 | 4246.8 | 1.36% |
| VCVio | Combined | 77 | 10586.5 | 10429.7 | 1.50% |
| ArkLib | Split | 5 | 2011.0 | 1959.0 | 2.65% |
| ArkLib | Combined | 24 | 8475.2 | 8322.6 | 1.83% |

Both comparisons agreed on success or failure, residual counts and hashes of the
pretty-printed goals throughout. These are single runs in a fixed order. Failed calls
have no recorded cost. The denominator changes with coverage, and the ArkLib split
sample is especially small. The figures do not bound whole-proof cost, rejected
calls or wall time. Fingerprints check for visible drift within a run. They are
neither portable identifiers nor a proof of definitional equality.

## A reason to prefer rewriting

In an `OptionT` bind over an opaque program, `refine forall_support_of_wp _ _ ?_`
followed by core generation can report that none of the candidate specs apply.
The same example works with an abstract polynomial or a constructor in place of a
reducible function returning that constructor. Merely inserting `dsimp only` also
made it work, even when the linter reported no change. This narrows the failure to
how the goal reaches matching. It does not establish which core operation is responsible.

The [PolyFun follow-up](https://github.com/dtumad/PolyFun/commit/f5c44dcf)
uses an equivalence. The [protocol tests](https://github.com/dtumad/VCVio/commit/e09e111cc)
check both the wrapper and the direct proof on the oracle specialization.

```lean
rw [MonadAttach.forall_support_iff_wp]
open scoped Std.WP MonadAttach.DemonicSpec MonadAttach.DemonicWP in
  vcgen +jp
all_goals grind
```

Review this rewrite first. On North Star Protocol 4 the previous version returned
one opaque WP. The rewrite returns three obligations about the possible outcomes.
`all_goals grind` then closes them. This is a case where the shorter list of
remaining goals was less useful. The simpler direct proof with
`OptionT.mem_support_run_bind` also still works.

The follow-up measurements on these two commits include the new signature test.
The first 16 PolyFun inputs and the 36 ArkLib inputs gave the same counts and
fingerprints as before for the split call. The protocol example above accounts
for the only changed split fingerprint across the 81 VCVio goals. Closure counts
on the shared inputs stayed the same.

| Rewrite run | Accepted, split | Over replay | Accepted, combined | Over replay |
|---|---:|---:|---:|---:|
| PolyFun | 17 of 17 | 4.21% | 17 of 17 | 1.86% |
| VCVio | 28 of 81 | 1.31% | 77 of 81 | 1.47% |
| ArkLib | 5 of 36 | 2.65% | 24 of 36 | 1.83% |

The protocol tests are the reason to keep the rewrite. On the shared PolyFun inputs it cost
about 39 more heartbeats in aggregate.

For a core discussion, start with whether a public goal-preparation operation can
serve both core and wrappers. The frontend copies the syntax tail and calls
`Sym.unfoldReducible` before `VCGen.inferProgType?`. A reusable parser and a query
that agrees with the actual driver would remove those dependencies. Separately,
the [equation rule test](https://github.com/dtumad/lean4/blob/0fd36d88/tests/elab/vcgenDependentEqSpec.lean)
fails on stock 4.37 at `ask.eq_1` and passes on the experimental stage-one compiler
based on `fe8482e6`. That is a different failure. No toolchain patch or global
change to `@[spec]` is needed for the library migration.

## Reproduction

The study branch stores the [harness](../../scripts/benchmark_integration.py),
[replay checker](../../scripts/summarize_integration.py), [ArkLib script](../../scripts/replay_arklib.py)
and [individual observations](pvcgen-integration). Each row identifies the file,
site ordinal and goal within the site. The scripts work on temporary source copies. The `rewrite-*.csv` files use PolyFun
`f5c44dcf` and VCVio `e09e111cc`. The other files use `0b6909a5` and `1a5e342a4`.
The PolyFun input is each line beginning with two spaces and `pvcgen`, including the
question form. Each is probed with a bare call, independently of the arguments in the
actual proof. For VCVio the input is the initial state of every North Star declaration.
The PolyFun `arithmetic` column uses `wp_norm` in place of the downstream arithmetic set.

Set `study` to the absolute path of this checkout. In separate worktrees at the
corresponding PolyFun and VCVio pins above, build the indicated tests and run the corresponding pair.

```sh
lake build PolyFunTest.Do.Pvcgen
lake env python3 "$study/scripts/benchmark_integration.py" polyfun > polyfun.csv

lake build VCVioTest.ProgramLogic.NorthStar
lake env python3 "$study/scripts/benchmark_integration.py" vcvio > vcvio.csv
```

Use the ArkLib checkout at `89f9c5a9a`, with `760dfae56` available locally. Set
`vcvio` to the VCVio checkout, set `work` to an empty scratch directory and use
a package override so the ArkLib manifest stays unchanged. For the independent
`--plain` check, keep the CSV and point the override at the earlier VCVio checkout
at `430a7cff5`. Run the replay script with `--plain` after the CSV path.

```sh
python3 - "$vcvio" > "$work/packages.json" <<'PY'
import json
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve()
manifest = json.loads((root / 'lake-manifest.json').read_text())
packages = []
for entry in json.loads(Path('lake-manifest.json').read_text())['packages']:
    if entry['name'] == 'VCVio':
        packages.append(entry)
packages.extend(manifest['packages'])
for entry in packages:
    path = root if entry['name'] == 'VCVio' else root / '.lake/packages' / entry['name']
    for key in ['url', 'subDir', 'rev', 'inputRev']:
        entry.pop(key, None)
    entry.update(type='path', dir=str(path), inherited=path != root)
print(json.dumps(dict(version=manifest['version'], packages=packages)))
PY

git diff --name-only 760dfae56^ 760dfae56 | sed 's/\.lean$//;s@/@.@g' |
  xargs lake --packages="$work/packages.json" build
lake --packages="$work/packages.json" env python3 "$study/scripts/benchmark_integration.py" ark \
  > "$work/arklib.csv"
lake --packages="$work/packages.json" env python3 -B "$study/scripts/replay_arklib.py" \
  "$work/arklib.csv" > "$work/simplifications.patch"
git apply --check "$work/simplifications.patch"

python3 "$study/scripts/summarize_integration.py" "$study"/docs/reading/pvcgen-integration/*.csv
```

The downstream replay is a file check against prebuilt dependencies. It does not
replace the ArkLib validation gate or imply that the remaining sites port cleanly.
