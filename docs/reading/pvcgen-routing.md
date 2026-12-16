# Where to use pvcgen

Start with the statement. An existing `Std.WP` triple already says which semantics to use.
A universal support property asks for all possible results. A probability-one statement can
sometimes be proved in the same way. A fractional bound generally needs the distribution.
Keeping these distinctions visible made two protocol proofs routine, at the cost of asking
the author to supply a cache split and the exceptional event in a game hop.

## A library boundary that can be tested

1. **Lean owns control flow.** Use `vcgen` for a native triple with the relevant specs.
   Bring a stronger triple into scope or pass it explicitly. Keep loop invariants and
   intermediate assertions in the proof. A residual condition is useful output.
2. **PolyFun owns the support interpretation.** The independent
   [scoped specs](https://github.com/Verified-zkEVM/PolyFun/pull/717) apply to an opaque
   computation, `OptionT` or `ExceptT`. They expose evidence for each possible result.
   Bind, primitive and supplied specs take priority. Closing the scope restores core's
   missing-spec diagnostic. The option rule uses the universe supported by core's option
   transformer. No global `WPMonad` choice or change to `Triple.option_elim` is needed.
3. **The optional [PolyFunTactic](https://github.com/dtumad/PolyFun/blob/b9fe291efd24cca98e933a5ce0fb9515ff1d5246/PolyFunTactic.lean)
   import supplies the syntax.** It runs core with the user's reading on a triple. For
   universal support it uses the demonic reading, opens the support rules and assertion
   instances locally, and enables sharing with `+jp`. The caller opts into
   `experimental.vcgen`. `import PolyFun` alone does not register the tactic.
4. **VCVio owns the probability bridges and exact equations.** The oracle adapter keeps
   the specialized support equivalence to preserve the instances for `ProbComp`. It
   tries the probability-one equivalence only when the uniform answer instance is
   available. A sufficient pointwise argument commits only on success. Comparing two
   expectations and evaluating averages remain exact. The fallback to PolyFun on
   non-oracle syntax has a regression test using `FreeM` through the VCVio import.

The [PolyFun tests](https://github.com/dtumad/PolyFun/blob/b9fe291efd24cca98e933a5ce0fb9515ff1d5246/PolyFunTest/Do/Pvcgen.lean)
exercise `FreeM`, transport along `Resumption.toITree`, and explicitly chosen partial and total
interpretations. The partial-correctness divergence example permits an impossible result.
There is no inference from a vacuous support claim to termination. The universal support
adapter does not guess how a caller intends to interpret divergence.

Two details mattered in the port. Core needs the base demonic instance when it reconstructs
the interpretation of a transformer bind. Without it the low-priority rule can treat
the whole bind as opaque. Core's assertion instances in `Std.WP` also matter for join
points. The sharing tests include a chain of twelve conditionals. Neither local scope
needs to leak into unrelated proofs.

## Measured changes

The [v4.37 baseline](https://github.com/dtumad/VCVio/tree/907f0085882136ccdf1b122d90341e451ec148ce)
is the head of [VCVio #1557](https://github.com/Verified-zkEVM/VCVio/pull/1557) checked on
2026-12-16, including [the indexed-call optimization](https://github.com/Verified-zkEVM/VCVio/pull/1550).
It pins PolyFun `606405cb`. The [adapter](https://github.com/dtumad/VCVio/tree/430a7cff55c5bc8fd0d3bbf19331b63cd33d293b)
pins [PolyFun b9fe291e](https://github.com/dtumad/PolyFun/tree/b9fe291efd24cca98e933a5ce0fb9515ff1d5246)
based on [#716](https://github.com/Verified-zkEVM/PolyFun/pull/716) at `31cc1571`.
Both use stock Lean 4.37.0. The 81 North Star statements match in order and text after
whitespace normalization. These numbers compare the whole stack, including the changed
PolyFun revision and the proof scripts.

| Measure | Baseline | Adapter |
|---|---:|---:|
| Closed by a bare `pvcgen` | 55 | 55 |
| Short proofs with choices or hints | 2 | 4 |
| Other manual proofs | 24 | 22 |
| Core calls during bare attempts | 26 | 30 |
| Heartbeats inside those core calls | 4,771 | 4,574 |
| Bare attempts, total | 162,084 | 149,167 |
| Bare attempts, median | 937 | 786 |
| Completed declarations, total | 100,485 | 86,141 |
| Completed declarations, median | 689 | 645 |

A bare attempt runs the public syntax on every original goal and then backtracks, even
when the goal closes. The second experiment measures each complete declaration with
its maintained proof, skipping the regression controls that deliberately try failing
tactics. It can cost **less** to check a supplied proof than to try a tactic once.
The counts are Lean heartbeats, rounded for display. They do not predict elapsed time.
[All paired observations](pvcgen-routing.csv) include slowdowns and residual goals
marked `left`.

| Case | What changed | Complete proof before | After |
|---|---|---:|---:|
| Protocol 4 | Opaque optional bind closes | 207 | 1,470 |
| Protocol 13 | Continuation bound closes | 409 | 91 |
| GameHop 1 | Proof names the exceptional event | 2,181 | 623 |
| StatefulOracle 2 | Proof splits equality of two keys | 19,645 | 9,182 |
| StatefulOracle 1 | Repeated key still closes | 1,988 | 4,070 |
| Protocol 3 | Inner support proof closes, outer simulation remains | 1,173 | 2,803 |

Most of the 14.3% complete-proof saving comes from **one cache proof**. Excluding it,
the totals are 80,840 and 76,959 (4.8% lower). The optional bind is simpler to read
and more expensive to check. The two loop goals in Structure are slower to try without
their invariants. The complete loop proofs already supply them. Bare attempts cost
about 8% less overall, with most of that difference in Independence 13.

An earlier comparison on `7b6b532c9` and `087b412b9` measured 124,991 and 111,243 for
complete declarations. The refreshed upgrade branch has shorter proofs of the last
two independence examples, so totals from the two baselines are not interchangeable.
The [earlier experiment](pvcgen-437.md) also compared raw core and explicit bridges.
Its combined checkpoint retained the case split and bad-event search, reaching 57
bare closures. The current adapter deliberately leaves those two choices to the proof.

### Core with explicit arguments

The examples below use [PolyFun at b9fe291e](https://github.com/dtumad/PolyFun/tree/b9fe291efd24cca98e933a5ce0fb9515ff1d5246).
These are whole declaration counts with the same finishing steps in both columns.

| Example | `pvcgen` | Explicit core |
|---|---:|---:|
| `FreeM` successor under a support bound | 273 | 282 |
| Opaque `OptionT` bind | 1,024 | 1,016 |
| Transport from a partial `ITree` interpretation to `Resumption` | 317 | 285 |
| Same transport for total correctness | 326 | 295 |
| A program using the `chooseTrue` handler and an explicit spec | 128 | 120 |

For the two support examples in `PolyFunTest/Do/Pvcgen.lean`, open `Std.WP` and
replace the `pvcgen` line with the following, instantiating the program and predicate
as in the goal. Keep the final `grind`.

```lean
  refine (toWPMonadDemonic_wp program predicate Lean.Order.bot).mp ?_
  open scoped MonadAttach.DemonicSpec MonadAttach.DemonicWP in
    vcgen +jp -errorOnMissingSpec
```

For each transport example use `vcgen -errorOnMissingSpec` directly. Plain `vcgen` stops
on the opaque `t` in these two examples. The flag leaves a condition that the existing
`simp only [ExactWPMonad.wp_pure]` and `assumption` discharge. In this setting direct
core is short and slightly cheaper. The reason to use the adapter is to avoid spelling out
the support bridge and remembering the scopes.

The handler control uses `PolyFunTest.Do.Transport` with its local instance. Give its
last example the name `flipped`, import `PolyFunTactic` and opt in to core. The following
client checks that a handler-specific fact survives dispatch. Replacing `pvcgen` with
`vcgen` gives the other column. Neither version needs a finishing tactic.

```lean
#count_heartbeats in
example : ⦃ True ⦄ (do let b ← flipTwo; pure (!b) : FreeM coinP Bool)
    ⦃ fun x => x = false ⦄ := by
  pvcgen [flipped]
```

## What to simplify next

| What the reader knows | Example | Preferred interface |
|---|---|---|
| The operation returns a value satisfying an invariant | Protocol 4 | Supply the two stage assumptions. Use the scoped opaque specs and let core split the transformer. |
| Every continuation already meets the bound | Protocol 13 | Apply the continuation bound while the continuation is still visible. |
| A particular key is queried again | StatefulOracle 2 | Split the equality in the proof. A reusable cache-consistency theorem would be more useful than a scan for cache syntax. |
| The games coincide outside one event | GameHop 1 | Name the event in `prEvent_le_prEvent_add_prEvent_of_imp`. Its identity is part of the argument. |
| The answer is fresh | Independence 12–13 | State freshness on reachable caches and use the presampling theorem. |
| The goal needs counting, reindexing or induction | Calculation and Independence | Prefer a measure or combinator lemma with a small, explicit premise. Check it against a second consumer before adding automation. |

The first two are good targets for one-command proofs. A proof with one explicit case split,
`pvcgen inv I`, `pvcgen [hf, hg] using cut` or `pvcgen <;> grind` can communicate the important
choice better than a search over the local context. The named set `pvcgen_simp` is passed
to simplification in ordinary Lean syntax. To suppress a member use
`attribute [-pvcgen_simp] foo in`. Reserve `pvcgen [-foo]` for default simp and core arguments.

## A focused question for Lean

The highest-value concrete issue is [construction of an equation rule for a dependent
result](https://github.com/dtumad/lean4/commit/0fd36d8895f20290fea170f8898bd23449c7f5d3).
The motivating VCVio examples are queries into one side of a sum. The reduced example
uses only `Std.WP` and `Std.Tactic.Do`. Both branches fail on stock 4.37 and pass with the
prototype built on `fe8482e67` (4.39.0-pre). The earlier [same-base comparison](pvcgen-437.md#a-distinct-failure-in-core)
also includes the unmodified 4.39.0-pre result. The library branches use stock Lean.
The prototype changes transparency only at construction of `wp_le_wp_of_eq`.
[Lean #16905](https://github.com/leanprover/lean4/issues/16905) still fails to apply the
register-read triple on the patched compiler. That failure needs separate diagnosis.

A second question is whether `vcgen` can expose a supported applicability check before it
prepares the grind context. PolyFun currently uses `Sym.unfoldReducible` followed by
`VCGen.inferProgType?`. Scope selection, join points and the opaque rules were enough
for these examples. There is little evidence here for a new hook for opaque calls,
a global eliminator spec or a general extension of core's lattice operations.

## Reproduce

In each of the two VCVio checkouts above, use the same
[benchmark script](../../scripts/benchmark-pvcgen.py) from the checkout containing this
report. Set `BENCH` to its absolute path.

```sh
lake build VCVioTest.ProgramLogic.NorthStar
lake env python3 "$BENCH" surface
lake env python3 "$BENCH" complete
```

Join the two modes for each checkout by tier and statement number. The paired CSV uses
`result`, `heartbeats` and `core_calls` from `surface`, and `heartbeats` from `complete`.
The `auto` mode in the earlier study calls the internal driver to identify route names.
Use `surface` to include the elaborator dispatch across both imports. Each command checks
the original proofs or their counted versions with Lean. The declaration counter assumes
the current corpus layout, including one-line `fail_if_success` controls.

The downstream check targets
[ArkLib #1850](https://github.com/Verified-zkEVM/ArkLib/pull/1850) at `89f9c5a9a`.
It builds `ArkLibTest.OracleReduction.NARG.FiatShamir.Completeness` using Lake package
overrides for the two local checkouts and matching pinned dependencies. This exercises
one actual use of `pvcgen`. It leaves the downstream manifests unchanged.

## Library changes for review

The upgrade heads are branches on forks. Review the differences against the pinned heads.
For a library PR, first use a base containing the upgrade and replace the downstream fork
pin with the corresponding upstream commit.

### PolyFun

**feat(wp): generate conditions for programs and their outputs**

[Compare with the upgrade](https://github.com/dtumad/PolyFun/compare/31cc157105ce8851c82780b7681cdb26f77d9761...b9fe291efd24cca98e933a5ce0fb9515ff1d5246).
The first commit carries the scoped rules in #717. The second adds an optional
`PolyFunTactic` import for `pvcgen`. It uses the WP already present in a triple or derives
one for universal support, then hands the program to core. The tests cover explicit specs,
loop invariants, opaque binds and transported interpretations. The module check allows
quoting core in this adapter and continues to forbid enabling the experimental option
for clients.

### VCVio

**refactor(pvcgen): choose the reading from the judgment and delegate support to PolyFun**

[Compare with the upgrade](https://github.com/dtumad/VCVio/compare/907f0085882136ccdf1b122d90341e451ec148ce...430a7cff55c5bc8fd0d3bbf19331b63cd33d293b).
The probability adapter keeps exact expectations and event bridges. Core and PolyFun
supply the support steps and continuation sharing. The indexed-call shortcut in #1550
still runs before unfolding an applicable equation. The two heartbeat limits in
`PvcgenSupport.lean` check both orders. The oracle elaborator yields generic programs to
PolyFun so that adding the VCVio import preserves binder names in the generic example.

On the 81 North Star statements two protocol steps now close automatically. One cache
proof needs a case split and one game hop names its bad event. The total number of bare
closures stays at 55. The adapter uses named simp sets, so removing a local rule from
`pvcgen_simp` uses that attribute directly.

## Draft Zulip post

**Using core vcgen with several WP interpretations**

We use `Std.WP` for both support and probability. On a universal support goal we supply the
demonic WP and run `vcgen +jp` with low-priority specs for opaque computations. That lets
ordinary bind rules handle the rest, including an `OptionT` bind. We keep sums and
probability bounds in the library.

Sebastian, is `Sym.unfoldReducible` followed by `VCGen.inferProgType?` the intended way for
a downstream tactic to tell whether a goal is ready for `vcgen`? We'd like to avoid
setting up grind twice and keep the interpretation already present in a triple.

We also found a [small dependent-result example](https://github.com/dtumad/lean4/blob/0fd36d8895f20290fea170f8898bd23449c7f5d3/tests/elab/vcgenDependentEqSpec.lean)
where core selects the equation but fails while constructing the rule.
[Using default transparency at that one application](https://github.com/dtumad/lean4/commit/0fd36d8895f20290fea170f8898bd23449c7f5d3)
works locally. Is that the right place to fix it?

## Draft Lean issue

**vcgen fails to construct an equation rule when the postcondition uses a reduced result type**

On Lean 4.37.0 (`8ace68f13`) and `fe8482e67`, both examples below should leave a reflexive
goal. Instead, `vcgen` selects `ask.eq_1` and reports an application type mismatch at
`wp_le_wp_of_eq`. The first WP instance has value type `Ans true` while the postcondition
has parameter type `Bool`. The second branch has the analogous problem at `Nat`.

```lean
import Std.WP
import Std.Tactic.Do

/- The postcondition selects the reduced result type, while the inferred WP instance
keeps the type family. Constructing the rule for `ask.eq_1` must accept both. -/
open Std.WP
set_option experimental.vcgen true

def Ans : Bool → Type
  | true => Bool
  | false => Nat

def value : (b : Bool) → Ans b
  | true => true
  | false => (1 : Nat)

@[spec] def ask (b : Bool) : Option (Ans b) := pure (value b)

example : ⦃ True ⦄ ask true ⦃ fun x : Bool => x = true ⦄ := by
  vcgen
  rfl

example : ⦃ True ⦄ ask false ⦃ fun x : Nat => x = 1 ⦄ := by
  vcgen
  rfl
```

An experimental change wraps only the `mkAppOptM` call in `eqSpecToWp?` in `withDefault`.
Both examples pass after rebuilding on `fe8482e67`. The register-read example in
[#16905](https://github.com/leanprover/lean4/issues/16905) still fails to apply a triple
on that build. Would a regression test and that localized change be welcome?
