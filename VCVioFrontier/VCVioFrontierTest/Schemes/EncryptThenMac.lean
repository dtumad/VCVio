/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVioFrontier.Schemes.EncryptThenMac
public import VCVioFrontierTest.Schemes.HashAndMac
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Tactic.RealizePPT

/-!
# The Encrypt-then-MAC certificate at a family of schemes

At the security parameter `n`, messages, ciphertexts, keys and tags are `n`-bit strings. The CCA
adversary makes one challenge query and returns whether it was answered. Its CPA reduction is then
strict PPT in `n`, with no hypothesis left open. The codecs of the two CCA oracles and of the CPA
challenge oracle come from decoders for pairs and optional values of bit strings.
-/

public section

namespace VCVioFrontierTest.EncryptThenMac

open Cslib (BitString)
open PFunctor PFunctor.BoundedCodec OracleSpec OracleComp Turing.MultiTapeTM
open Cslib.Probability VCVioFrontier VCVioFrontierTest.HashAndMac

/-- The encryption that returns its message. The certificate asks nothing of the encryption
scheme. -/
@[expose] noncomputable def enc (n : ℕ) :
    SymmEncAlg ProbComp (BitString n) (BitString n) (BitString n) where
  keygen := Cslib.ProbComp.uniform (BitString n)
  encrypt _ m := pure m
  decrypt _ c := pure (some c)

/-- The codec of pairs of messages and optional tagged ciphertexts. -/
@[expose] noncomputable def taggedCodec : ∀ n : ℕ,
    BoundedCodec Unit (BitString n × BitString n) fun _ => Option (BitString n × BitString n) :=
  ofDecoders (input := encUnary) (.prod (.bitString .id') (.bitString .id'))
    (.option (.prod (.bitString .id') (.bitString .id'))) (fun n => 3 * n + 2) fun n r => by
      cases r
      · simp
      · simp
        omega

/-- The codec of pairs of strings and optional strings: pairs of messages with optional ciphertexts,
and tagged ciphertexts with optional messages. -/
@[expose] noncomputable def plainCodec : ∀ n : ℕ,
    BoundedCodec Unit (BitString n × BitString n) fun _ => Option (BitString n) :=
  ofDecoders (input := encUnary) (.prod (.bitString .id') (.bitString .id'))
    (.option (.bitString .id')) (fun n => n + 1) fun n r => by cases r <;> simp

theorem taggedCodec_isUniform :
    IsUniform encUnary encUnit taggedCodec fun n => encProd (encBitString n) (encBitString n) :=
  isUniform_ofDecoders _ _ _ (by realize_ppt)

theorem plainCodec_isUniform :
    IsUniform encUnary encUnit plainCodec fun n => encProd (encBitString n) (encBitString n) :=
  isUniform_ofDecoders _ _ _ (by realize_ppt)

/-- Make one challenge query, on the zero message twice, and return whether it was answered. -/
@[expose] noncomputable def adversary (n : ℕ) :
    (EncryptThenMac.scheme (enc n) (mac n)).IND_CCA_Adversary :=
  Option.isSome <$> (liftM ((EncryptThenMac.ccaSpec (BitString n) (BitString n) (BitString n)).query
    (.inl (.inr (BitString.ofList n [], BitString.ofList n [])))) :
      OracleComp _ (Option (BitString n × BitString n)))

theorem adversary_isPPT : IsOraclePPTAlong (fun n => oracleLens₂ (taggedCodec n) (plainCodec n))
    encUnary (fun _ => encBool) adversary := by
  have hzero := dcomputableInPolyTime_ofList (.id' : ComputableInPolyTime _ encUnary _) (.const [])
  have hcall : IsOraclePPTAlong (fun n => oracleLens₂ (taggedCodec n) (plainCodec n)) encUnary
      (fun n => encSilentOption (encProd (encBitString n) (encBitString n))) fun n =>
        (liftM ((EncryptThenMac.ccaSpec (BitString n) (BitString n) (BitString n)).query
          (.inl (.inr (BitString.ofList n [], BitString.ofList n [])))) : OracleComp _ _) :=
    isOraclePPTAlong_oracleLens₂_iff.mpr
      (.call (taggedCodec_isUniform.sum plainCodec_isUniform) (hzero.prod hzero).inl)
  have hsome : DComputableInPolyTime
      (fun y : Σ n, Option (BitString n × BitString n) => y.2.elim false fun _ => true)
      (encSigma encUnary fun n => encSilentOption (encProd (encBitString n) (encBitString n)))
      fun _ => encBool :=
    .optionElim .snd (.const [false] fun _ => rfl) (.const [true] fun _ => rfl)
  exact hcall.map (g := fun _ => Option.isSome) (hsome.of_enc_eq fun y => by cases y.2 <;> rfl)

/-- The CPA reduction at the family is strict PPT in `n`. -/
theorem cpaReduction_isPPT : IsOraclePPTAlong (fun n => oracleLens (plainCodec n)) encUnary
    (fun _ => encBool) fun n => EncryptThenMac.cpaReduction (enc n) (mac n) (adversary n) :=
  EncryptThenMac.isOraclePPTAlong_cpaReduction taggedCodec_isUniform plainCodec_isUniform
    plainCodec_isUniform (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) adversary_isPPT
    ComputableInPolyTime.id'.uniformBitString
    (mask_polyTime ((ComputableInPolyTime.sigmaFst _ _).comp (.sigmaFst _ _))
      ((DComputableInPolyTime.snd (encB := encBitString)).comp (.sigmaFst _ _))
      (DComputableInPolyTime.snd (encB := fun y : Σ n, BitString n => encBitString y.1))).isPPTOn

end VCVioFrontierTest.EncryptThenMac
