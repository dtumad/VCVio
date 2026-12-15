# Output predicates

Use `MonadAttach.AllOutputs p x` for `allOutputsSatisfy p x` and
`MonadAttach.SomeOutput p x` for `someOutputSatisfies p x`. Both are available from
`VCVio.EvalDist.Defs.Support`. The restricted-response predicates in `OracleComp` keep their names.

Open `MonadAttach` and change the lemma prefixes `allOutputsSatisfy_` and
`someOutputSatisfies_` to `allOutputs_` and `someOutput_`. The suffixes
`iff_forall_support`, `iff_exists_support`, `pure`, `bind` and `mono` keep their meanings.
Use `allOutputs_mono h (x := mx)` for `allOutputsSatisfy_mono h mx` and the same change for
`someOutput_mono`. The bind lemmas take the predicate first and expose the outer quantifier
over the support. For example, use `rw [allOutputs_bind p mx f]` and then `intro a ha`.
