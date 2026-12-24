/-
Copyright (c) 2025 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.EvalDist.Monad.Support
public import VCVio.EvalDist.Defs.Measure
public import VCVio.EvalDist.ProbabilityNotation
public import ToMathlib.Data.ENNReal.Gauss

/-!
# Support of computations with `bind`

This file registers the monad laws `bind_pure`, `bind_assoc`, `map_pure` and `Functor.map_map`
as `grind` rewrites. `support_bind_assoc` reassociates binds under `support` first.
The file also gives the support of a bind `mx >>= fun _ => my` whose continuation
ignores its input: the support of `my` when `mx` has a possible output, and empty otherwise.

Support and finite support are `support` and `finSupport` from
`VCVio/EvalDist/Defs/Support.lean`: the set of values a computation can return, given by
`MonadAttach m`, and the same set as a `Finset`, given by `HasEvalFinset m`.
The constant-continuation lemmas assume
`[LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]`.
-/

@[expose] public section

universe u v w

variable {α β γ : Type u} {m : Type u → Type v}

/- E-matching can use a hypothesis to expose the inner bind. Lean already registers
`pure_bind` in `Init.Control.Lawful`. -/
attribute [grind =] bind_pure bind_assoc map_pure Functor.map_map

/-- Right-associate a bind under a support observation before matching support rules.
Otherwise both associations generate intermediate witnesses during a failed search. -/
@[grind norm]
lemma support_bind_assoc [Monad m] [LawfulMonad m] [MonadAttach m]
    (mx : m α) (f : α → m β) (g : β → m γ) :
    support (mx >>= f >>= g) = support (mx >>= fun x => f x >>= g) :=
  congrArg support (bind_assoc mx f g)

section support

variable [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]

lemma support_bind_const (mx : m α) (my : m β) :
    support (mx >>= fun _ => my) = {y ∈ support my | (support mx).Nonempty} := by
  grind [= Set.Nonempty]

lemma finSupport_bind_const [HasEvalFinset m]
    [DecidableEq β] [DecidableEq α] (mx : m α) (my : m β) :
    finSupport (mx >>= fun _ => my) = if (finSupport mx).Nonempty then finSupport my else ∅ := by
  ext x
  simp only [finSupport_bind, Finset.mem_biUnion]
  split_ifs <;> simp_all [Finset.nonempty_def]

end support
