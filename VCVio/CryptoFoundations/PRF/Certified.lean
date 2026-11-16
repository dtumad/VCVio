/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Semantics.Correspondence
public import VCVio.CryptoFoundations.PRF

/-!
# Pseudorandom functions from certified meanings

PolyFun's `CertifiedMeaning input output` pairs a meaning on a semantic carrier with an
implementation on represented values, and proves that at every encoded input the meaning computes
the encoding of the implementation's result.

* `PRFScheme.ofCertified keygen f` is the PRF that evaluates `f`'s implementation.
  `PRFScheme.ofCertified_eq` identifies it with any PRF that has the same key generation and whose
  evaluation `f`'s meaning computes.

The construction is generic in the carriers, and no proof here evaluates a meaning or an
implementation.
-/

public section

namespace PRFScheme

open Control.Semantics

variable {K D R : Type} {S T : Type*} {input : K × D ↪ S} {output : R ↪ T}

/-- The PRF with key generation `keygen` whose evaluation is the implementation of `f`. -/
@[expose] def ofCertified (keygen : ProbComp K) (f : CertifiedMeaning input output) :
    PRFScheme K D R where
  keygen := keygen
  eval k x := f.implementation (k, x)

@[simp] theorem ofCertified_keygen (keygen : ProbComp K) (f : CertifiedMeaning input output) :
    (ofCertified keygen f).keygen = keygen := rfl

@[simp] theorem ofCertified_eval (keygen : ProbComp K) (f : CertifiedMeaning input output) (k : K)
    (x : D) : (ofCertified keygen f).eval k x = f.implementation (k, x) := rfl

/-- The outputs of `ofCertified keygen f` encode what `f`'s meaning computes. -/
theorem output_ofCertified_eval (keygen : ProbComp K) (f : CertifiedMeaning input output) (k : K)
    (x : D) : output ((ofCertified keygen f).eval k x) = f.meaning (input (k, x)) :=
  (f.correct _).symm

/-- A certified PRF is any PRF with its key generation whose evaluation its meaning computes. -/
theorem ofCertified_eq {keygen : ProbComp K} (f : CertifiedMeaning input output)
    {prf : PRFScheme K D R} (hk : keygen = prf.keygen)
    (h : ∀ k x, f.meaning (input (k, x)) = output (prf.eval k x)) :
    ofCertified keygen f = prf := by
  subst hk
  change PRFScheme.mk _ _ = PRFScheme.mk _ _
  refine congrArg (PRFScheme.mk _) (funext fun k => funext fun x => output.injective ?_)
  exact (f.correct (k, x)).symm.trans (h k x)

end PRFScheme
