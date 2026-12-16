# What should vcgen solve for a probability proof?

Check the program before evaluating its probability. If a bound on every continuation is
already available, applying it avoids building a sum. If the program has shared control flow
and the property is certain, a support proof can let core prove each continuation once.
Both changes leave the program-specific reasoning in Lean's existing rules.

This is a comparison on the upgrade branch, accessed 2026-12-16. The code under test is
[VCVio #1557](https://github.com/Verified-zkEVM/VCVio/pull/1557) at `7b6b532c9`, with
[PolyFun #716](https://github.com/Verified-zkEVM/PolyFun/pull/716) at `606405cb0`.
The two tracking issues are [VCVio #1155](https://github.com/Verified-zkEVM/VCVio/issues/1155)
and [PolyFun #619](https://github.com/Verified-zkEVM/PolyFun/issues/619).

The [follow-up comparison](pvcgen-routing.md) measures the PolyFun adapter on newer
upgrade heads. It counts complete declarations as well as attempts on the original goals.

## What changed on the same 81 statements?

Each row tries plain `pvcgen` once at the start of each declaration in the eight
[North Star tiers](../../VCVioTest/ProgramLogic/NorthStar.lean). The two loop proofs still
need invariants and parity hints. The gap count excludes those two proofs. The last two
calculation tests also have separate guards after induction. Their initial goals count once.

| Source | Closed | With hints | Gaps | Approximate total heartbeats |
|---|---:|---:|---:|---:|
| Lean 4.36, `380c9090d` | 55 | 2 | 24 | 203,100 |
| Lean 4.37, `07f4c4874` | 55 | 2 | 24 | 161,700 |
| Lean 4.37, `7b6b532c9` | 55 | 2 | 24 | 162,000 |
| Three changes on `7b6b532c9`, `3985d7585` | 57 | 2 | 22 | 158,900 |
| Pending changes on `7b6b532c9` | 58 | 2 | 21 | 159,600 |
| Pending changes plus all three | 60 | 2 | 19 | 156,400 |

The 4.36 to 4.37 comparison includes dependency and source changes. It cannot isolate a
compiler speedup. Treat the heartbeats as a cost comparison within this corpus. Workload,
toolchain and instrumentation all affect the totals.

The pending rows are local integration experiments. The inputs were
[#1548](https://github.com/Verified-zkEVM/VCVio/pull/1548) at `b41815457`,
[#1550](https://github.com/Verified-zkEVM/VCVio/pull/1550) at `a9281d1e2`,
[#1553](https://github.com/Verified-zkEVM/VCVio/pull/1553) at `5e97b1d14`,
[#1554](https://github.com/Verified-zkEVM/VCVio/pull/1554) at `c1cd5279a` and
[#1555](https://github.com/Verified-zkEVM/VCVio/pull/1555) at `2d8f1edba`.
They include a **partial** port of [#1442](https://github.com/Verified-zkEVM/VCVio/pull/1442)
at `63fcbb1d6` for the exception-postcondition equations. The probability-bounded module
stayed at the 4.37 version. The finite-sum proof needed an exception postcondition.
The extra three closures are Independence 2–4. The independent changes below close
Protocol 4 and 13. The integration check covers the targeted program-logic tests.

## Where core contributes

The public statements usually speak about probabilities, expectations and supports.
Raw core tactics need a representation of those goals as triples or weakest preconditions.
The denominator below includes the whole corpus to show how much translation is needed.
These numbers do not measure performance on arbitrary native triples.

| Attempt at the original goal on `7b6b532c9` | Closed |
|---|---:|
| Core `vcgen` directly | 0 |
| One bridge followed by `vcgen` | 6 |
| Same bridge with lower rules and `vcgen with finish` | 7 |
| Add pointwise rules in scope | 10 |
| Also register four local `vcgen_simp` lemmas | 7 |
| Named `pvcgen` routes in isolation, support / triple / pointwise / lower / compute / programs | 1 / 1 / 16 / 3 / 50 / 4 |
| Default `pvcgen` | 55 |

The bridge tries a probability-one triple, a lower-bound triple or the necessary
interpretation of a support goal, then falls through to the unmodified goal. Named
routes include common preprocessing, which can close a goal before the route runs.
The successes overlap.

Of roughly 162,000 heartbeats spent on the default attempts, about 98,500 went to the
26 that left goals. Measuring the 26 existing proofs with the failure guards removed
gave about 51,700. Those proofs include hints, further calls to `pvcgen` and induction.
They give a reference for the cost of the existing proofs.

A wrapper around core's elaborator recorded 26 entries and about 4,770 heartbeats
inside them. This counts explicit `vcgen` calls, excluding the surrounding tactic's
preparation and finishing work. A separate probe timed each call to `tryRoute`,
including retries after a split. The 64 compute attempts spent about 120,500 heartbeats,
88,900 of them on attempts that left goals. Some of that work supplies useful residual
goals. Forcing compute ahead of pointwise and lower on every goal changed the core
entry count from 26 to 7 and the total from 162,063 to 162,014. It closed the same
statements. Keep the current ordering and address expensive failed computations first.

## Three independent changes

* [Bound a continuation before evaluating the draw](https://github.com/dtumad/VCVio/commit/15663595f1e3580006ded2e870f940554f0acc04).
  In the compute route, restore the bind shape and try the existing bound with the
  hypothesis in context. The support-restricted version suffices too. The opaque prefix
  in Protocol 12 went from about 1,837 heartbeats to 45. A uniform challenge in Protocol 13
  went from 1,470 with a remaining average to 41 and closed. The control removes the bound.
* [Resume on transformer branches](https://github.com/dtumad/VCVio/commit/a9d335b5b67fc4355cde649e4106419d60db22f7).
  After splitting an opaque result, `dsimp only` left a successful `pushOption` around the
  next weakest precondition. `simp only` with the same four constructor equations and
  `binderNameHint` exposes it. Protocol 4 closes, and the support proof in Protocol 3
  shrinks. The outer event in Protocol 3 still needs a semantic argument. Protocol 4
  costs about 6,605 heartbeats against 5,248 for the failed attempt and 121 for the
  existing explicit proof. This improves coverage at a real cost. The regression also
  checks an opaque second stage in `ExceptT`.
* [Share a certain event's continuation](https://github.com/dtumad/VCVio/commit/960d321e073cc76bf1a6c6f80db7e238c18b9f54).
  Recognize a join point using core's predicate. For a probability-one event under
  uniform answer measures, use `OracleComp.prEvent_eq_one_iff`, then the existing
  necessary interpretation and `vcgen +jp`. Only keep a completed proof. A regression
  exercises fallback to a probability hypothesis. The stress case sits outside the 81.

### A control-flow stress test

Starting at a natural number `x`, conditionally add 1 through n in sequence and prove
that the result is at least `x`. Each column measures one declaration with
`#count_heartbeats`. The pointwise failures are diagnostic runs. The regular regression
uses the default budget.

| Conditionals | Old pointwise route | New support route on the event | Native bounded triple |
|---:|---:|---:|---:|
| 1 | 523 | 420 | 267 |
| 4 | 5,471, open | 964 | 414 |
| 8 | 137,007, open | 1,815 | 644 |
| 12 | 2,977,632, open | 3,059 | 1,248 |

In the lower reading, one is below the top of the extended nonnegative reals. In the
bounded `Prob` reading, one is top. The last column starts directly at a triple with
that precondition, runs `vcgen +jp`, reduces the indicator obligation to its proposition
with a local lemma and uses `grind`. It omits the cost of translating an event to a triple.
That reading is worth testing next on nonuniform or almost-sure goals. The support
equivalence used here requires uniform answer measures.

## Rules and normalization

A local experiment registered the relation-to-inequality lemma, true and false indicator
lemmas, and Boolean disjunction with true using `vcgen_simp`. It let core finish a small
coin example but lost Structure 5, 7 and 10 in the bridged comparison. Registering just the two indicator rules reproduced all three
losses. The relation lemma alone and the Boolean lemma alone each preserved all nine
Structure closures. With `vcgen -simp`,
`simp only [wp_norm]` normalized the order relation on the same coin example and left the
indicator to the final simplifier. A local `vcgen_rintro` rule for a Boolean universally
quantified binder split it into two goals. Use such rules where constructor cases are the
desired interface. Splitting every Boolean draw can multiply the remaining goals.

Keep the [PolyFun branch rule for Option.elim](https://github.com/dtumad/PolyFun/blob/f36a6632af7d977e840751eeb07d6f718328f28b/PolyFun/Control/Monad/ExactWP.lean#L318)
as a composition lemma. On Lean 4.37, locally registering its Type-specialized version
as a spec for two pure branches left a metavariable for the successful branch's
precondition and a goal of type `Prop`. Explicitly passing the rule had the same result.
Dispatching on the option, simplifying the eliminator and running core with finish
worked. [Lean #15733](https://github.com/leanprover/lean4/issues/15733) concerns arguments
determined only by a precondition. Adding a global spec would expose that problem to
more callers.

### Optional runs before lowering

On the pending integration with the three changes, the following **local** script solved
all six remaining Protocol goals, in declaration order 1, 2, 3, 5, 6 and 14. It used
about 185, 261, 7,552, 171, 178 and 66 heartbeats respectively. The hardest case is
the support proof for the two-stage verifier. These are additional explicit proofs,
excluded from the automatic totals.

```lean
local macro "proofBySupport" : tactic => `(tactic|
  first
  | (apply OptionT.prEvent_mk_pos_iff)
  | (apply OptionT.prEvent_mk_run'_eq_zero_of_forall_none; assumption)
  | (apply OptionT.prEvent_mk_run'_eq_one_of_forall_isSome; assumption)
  | (try rw [OptionT.prEvent_liftM_bind_mk]
     try refine le_of_eq (Eq.symm ?_)
     apply OptionT.prEvent_mk_simulateQ_run'_eq_one_of_support
     first | assumption | pvcgen support))
```

This uses the imports and open namespaces of the Protocol tier. Keep the simulation
theorems with their semantics. A follow-up could let an explicitly supplied event
rule run before `stepOptionT` lowers the event to an expectation. Test that design
against user-supplied specifications and erasures before adding another automatic route.

## Next proofs by expected effort

The [statement-level measurements](pvcgen-437.csv) index each declaration by tier,
ordinal and source line on `7b6b532c9`. Heartbeats are rounded per declaration.
The effort column estimates what the author should supply for the 26 baseline misses.
It is a judgment about the API, independent of the measured cost. Blank entries
already close. A route of `left` means that the attempt left goals.

| Effort | Expected input | Baseline misses | Closed in the combined experiment |
|---|---|---:|---:|
| 1 | One existing law or a hypothesis | 7 | 2 |
| 2 | A composition, invariant or semantic reduction | 13 | 3 |
| 3 | An induction, bijection or counting argument | 6 | 0 |

The seven first-group attempts spent about 23,400 heartbeats. Their existing proofs
spent about 980. This suggests prioritizing the probability laws that can be applied
while the event is still visible.

| Expected work for the author | Current example | Next step |
|---|---|---|
| Apply a theorem with the visible assumptions | Calculation 3, birthday bound, about 9,312 heartbeats for an unsuccessful search against 7 for the direct proof | Keep the explicit bound or allow a selected theorem before computing. Avoid searching every probability inequality. |
| Use support evidence for acceptance or rejection | Protocol 1–3, 5–6 and 14 | Apply the optional-event lemmas before lowering the event. Use the simulation and lift lemmas from #1554 where they match. |
| Distinguish two cache keys | StatefulOracle 2, about 19,325 heartbeats even though solved | Profile the split and repeated evaluation of the shared prefix. |
| State the assumption that makes a draw fresh | Independence 12–13, about 9,156 and 22,071 heartbeats | Use the fresh-query decomposition from #1548 and supply the support invariant explicitly. |
| Choose an induction or a counting argument | Calculation 4–5 and the affine-pair cases | Keep the mathematical step visible. Automate the algebra after the step. |

[ArkLib #1710](https://github.com/Verified-zkEVM/ArkLib/pull/1710) at `760dfae56`
pins Lean 4.36 and VCVio `a67dc14a1`. The Hachi end-piece proof simplifies the prover
before computing, and the identity verifier simplifies its run before invoking
`pvcgen`. The 4.37 checks use the corresponding shapes in Protocol and PvcgenSupport.
They do not establish a downstream ArkLib build.

## A distinct failure in core

The two tail queries in [CoreVCGen.lean](../../VCVioTest/ProgramLogic/CoreVCGen.lean)
use the summand's answer type in the postcondition. An equation spec is selected, but
while constructing the rule core checks the supplied weakest-precondition instance
against the reduced result type. A minimal example is an option-valued function whose
result family reduces to Bool at true and Nat at false.

[The Lean prototype](https://github.com/dtumad/lean4/commit/0fd36d8895f20290fea170f8898bd23449c7f5d3) changes just the
construction of the application of the equality-to-WP lemma to use default transparency.
The initial candidate check and the rule cache are unchanged. Both branches failed on
`fe8482e67` (4.39.0-pre) and passed on the rebuilt fork. In a separate 4.37 experiment
a local copy of the relevant elaborator functions ran through the registered grind
tactic. The unchanged control failed on the two original VCVio queries. With the change
both went through without the explicit change of postcondition type. This experiment
did not replace VCVio's pinned toolchain.

[Lean #16905](https://github.com/leanprover/lean4/issues/16905) still reported no
applicable spec in both the patched 4.37 experiment and the rebuilt compiler. Its
candidate is a triple for a register read. Keep it separate from failure to construct
an equality rule. Other useful controls are [projection arguments](https://github.com/leanprover/lean4/issues/15732),
[conditional splitting](https://github.com/leanprover/lean4/issues/15729) and
[recursive equations](https://github.com/leanprover/lean4/issues/15728). No results
on those issues are implied by the equality-rule change.

## Reproduce the comparison

Each independent change passed the North Star, PvcgenSupport, PvcgenLemmas,
VCGenCoreDelegation, CoreVCGen and UnaryProbability builds. The three-change checkpoint
`3985d7585` passed `./scripts/validate.sh --lint --test --axioms`. The sweep covered 42,748
declarations with no sorry or nonstandard axiom dependencies. The optional native FFI
suites were outside this run. The rebuilt Lean prototype passed all 60 tests selected
by the regular expression `vcgen|VCGen`.

Run these commands from a VCVio checkout. To measure an older pin, use the same script
by absolute path from that checkout after building its tests.

```sh
lake build VCVioTest.ProgramLogic.NorthStar VCVioTest.ProgramLogic.PvcgenSupport
lake env python3 scripts/benchmark-pvcgen.py auto
lake env python3 scripts/benchmark-pvcgen.py pointwise-finish Structure
lake env python3 scripts/benchmark-pvcgen.py compute Protocol
```

The [probe](../../scripts/benchmark-pvcgen.py) inserts a backtracking attempt in a
temporary copy, then checks the original proof. Rows identify the file and one-based
declaration ordinal. Sum the heartbeat columns for a run, counting closed rows only
when the remaining-goal count is zero. A rejected route has no total in the CSV.
Internal counters are divided by 1,000. Probe overhead and fresh names cause small
variation. The script reproduces the tactic comparisons. The route-order, existing-proof
and native bounded-triple controls above were separate experiments.
