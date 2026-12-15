/-
Copyright (c) 2025 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import Mathlib.Data.Finset.Basic
public import ToMathlib.Data.Set.Functor
public import PolyFun.Control.Monad.Support.Instances

/-!
# Support of a Monadic Computation

The support `support mx` of a computation `mx : m α` is the set of values that `mx` can return.
It is a possibility notion, not a probability: it says which outputs can occur, with no weights.
This file exports PolyFun's `MonadAttach.support` under the name `support`, and adds a finite
version for monads whose computations have finitely many possible outputs.

## Main definitions

* `support mx`: the set of possible outputs of `mx`, from `MonadAttach`.
* `HasEvalFinset m`: the possible outputs of each computation in `m` form a finite set,
  `finSupport mx : Finset α`, when `α` has decidable equality.
* `MonadAttach.AllOutputs p mx`, `MonadAttach.SomeOutput p mx`: all or some of the possible
  outputs of `mx` satisfy `p`.
* `HasEvalSet.Decidable m`: membership in `support mx` is decidable for every computation in `m`.

## Main statements

* `HasEvalFinset.coe_finSupport`: `finSupport mx`, viewed as a set, is `support mx`.
* `mem_finSupport_iff_mem_support`: `x ∈ finSupport mx` exactly when `x ∈ support mx`.
-/

@[expose] public section

universe u v w

variable {m : Type u → Type v} {α β γ : Type u}

section support

export MonadAttach (support)

/-- Each computation in the monad `m` has a finite set of possible outputs, `finSupport mx`,
whose coercion to a set is `support mx`. The output type must have decidable equality, which
`Finset` operations such as `Finset.biUnion` need.

`finSupport` is not stated as a monad morphism `m →ᵐ Finset` (`MonadHom`) because `Finset` has
no `Monad` instance. -/
class HasEvalFinset (m : Type u → Type v) [MonadAttach m] where
  /-- The finite set of possible outputs of `mx`, whose coercion to a set is `support mx`. -/
  finSupport {α : Type u} [DecidableEq α] (mx : m α) : Finset α
  /-- The finite support, viewed as a set, is the support. -/
  coe_finSupport {α : Type u} [DecidableEq α] (mx : m α) :
    (↑(finSupport mx) : Set α) = support mx

export HasEvalFinset (finSupport coe_finSupport)

attribute [simp, grind =] coe_finSupport

@[grind =, aesop unsafe norm]
lemma mem_finSupport_iff_mem_support [MonadAttach m] [HasEvalFinset m] [DecidableEq α]
    (mx : m α) (x : α) : x ∈ finSupport mx ↔ x ∈ support mx := by
  rw [← Finset.mem_coe, coe_finSupport]

lemma finSupport_eq_iff_support_eq_coe [MonadAttach m] [HasEvalFinset m] [DecidableEq α]
    (mx : m α) (s : Finset α) : finSupport mx = s ↔ support mx = ↑s := by grind

@[aesop unsafe 60% apply]
lemma finSupport_eq_of_support_eq_coe [MonadAttach m] [HasEvalFinset m] [DecidableEq α]
    {mx : m α} {s : Finset α} (h : support mx = ↑s) : finSupport mx = s := by grind

@[aesop unsafe 85% apply]
lemma mem_finSupport_of_mem_support [MonadAttach m] [HasEvalFinset m] [DecidableEq α]
    {mx : m α} {x : α} (h : x ∈ support mx) : x ∈ finSupport mx := by grind

lemma mem_support_of_mem_finSupport [MonadAttach m] [HasEvalFinset m] [DecidableEq α]
    {mx : m α} {x : α} (h : x ∈ finSupport mx) : x ∈ support mx := by grind

@[aesop unsafe 85% apply]
lemma not_mem_finSupport_of_not_mem_support [MonadAttach m] [HasEvalFinset m] [DecidableEq α]
    {mx : m α} {x : α} (h : x ∉ support mx) : x ∉ finSupport mx := by grind

lemma not_mem_support_of_not_mem_finSupport [MonadAttach m] [HasEvalFinset m] [DecidableEq α]
    {mx : m α} {x : α} (h : x ∉ finSupport mx) : x ∉ support mx := by grind

end support

variable (p : Prop) [Decidable p]

lemma support_ite [MonadAttach m] (mx mx' : m α) :
    support (if p then mx else mx') = if p then support mx else support mx' := by aesop

@[simp] lemma finSupport_ite [MonadAttach m] [HasEvalFinset m] [DecidableEq α] (mx mx' : m α) :
    finSupport (if p then mx else mx') = if p then finSupport mx else finSupport mx' := by aesop

lemma support_eqRec [MonadAttach m] (h : α = β) (mx : m α) :
    support (h ▸ mx : m β) = h ▸ support mx := by grind

-- dtumad: this is not really useful in this form very often...
lemma finSupport_eqRec {m} [hms : MonadAttach m] [hmfs : HasEvalFinset m]
    [hα : DecidableEq α] (h : α = β) (mx : m α) :
    (@finSupport m hms hmfs β (h ▸ hα) (h ▸ mx : m β) : Finset β) =
      (h ▸ (@finSupport m hms hmfs α hα mx : Finset α) : Finset β) := by grind

section decidable

/-- Decides membership in `support mx` for each result type `α` and computation `mx : m α`. -/
protected class HasEvalSet.Decidable (m : Type u → Type v) [MonadAttach m] where
  /-- A decision procedure for whether a value is a possible output of `mx`. -/
  mem_support_decidable {α : Type u} (mx : m α) : DecidablePred (· ∈ support mx)

instance decidablePred_mem_support [MonadAttach m] [HasEvalSet.Decidable m]
    (mx : m α) : DecidablePred (· ∈ support mx) :=
  HasEvalSet.Decidable.mem_support_decidable mx

instance decidablePred_mem_finSupport [MonadAttach m] [HasEvalSet.Decidable m] [HasEvalFinset m]
    [DecidableEq α] (mx : m α) : DecidablePred (· ∈ finSupport mx) := by
  simpa only [mem_finSupport_iff_mem_support] using decidablePred_mem_support mx

end decidable
