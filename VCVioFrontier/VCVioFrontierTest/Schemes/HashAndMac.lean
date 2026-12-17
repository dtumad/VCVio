/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import VCVioFrontier.Schemes.HashAndMac
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Tactic.RealizePPT

/-!
# The Hash-and-MAC certificates at a family of schemes

At the security parameter `n`, keys, digests and tags are `n`-bit strings and messages are
`2 * n`-bit strings. The hash and the tag are the exclusive or with the key, which is insecure but
computable in polynomial time. The forger makes one tagging query and returns the answer. Both
reductions are then strict PPT in `n`, with no hypothesis left open: the hypotheses of the
certificates hold together for types that grow with the parameter.
-/

public section

namespace VCVioFrontierTest.HashAndMac

open Cslib (BitString)
open PFunctor PFunctor.BoundedCodec OracleSpec OracleComp CollisionResistance Turing.MultiTapeTM
open Cslib.Probability VCVioFrontier

/-- The exclusive or of `n` bits of two words. -/
@[expose] def mask (n : ℕ) (v w : List Bool) : BitString n :=
  BitString.ofList n (BitString.listXor n [v, w])

/-- A hash with `n`-bit keys and digests: the key masks the first `n` bits of the message. -/
@[expose] noncomputable def hash (n : ℕ) :
    KeyedHashFamily (BitString n) (BitString (2 * n)) (BitString n) where
  keygen := Cslib.ProbComp.uniform (BitString n)
  hash s msg := mask n (List.ofFn s) (List.ofFn msg)

/-- A MAC with `n`-bit keys, messages and tags: the key masks the message. -/
@[expose] noncomputable def mac (n : ℕ) :
    MacAlg ProbComp (BitString n) (BitString n) (BitString n) where
  keygen := Cslib.ProbComp.uniform (BitString n)
  tag k d := pure (mask n (List.ofFn k) (List.ofFn d))
  verify k d τ := pure (decide (τ = mask n (List.ofFn k) (List.ofFn d)))

/-- Query the tagging oracle on the zero message, and return the answer. -/
@[expose] noncomputable def forger (n : ℕ) :
    (HashAndMac.scheme (mac n) (hash n)).UnforgeableAdversary where
  main := (fun τ => (BitString.ofList (2 * n) [], τ)) <$>
    (liftM ((unifSpec + (BitString (2 * n) →ₒ BitString n)).query
      (.inr (BitString.ofList (2 * n) []))) : OracleComp _ (BitString n))

theorem mask_polyTime {X : Type} {input : X ↪ List Bool} {n : X → ℕ} {v w : X → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hv : ComputableInPolyTime v input encBits)
    (hw : ComputableInPolyTime w input encBits) :
    DComputableInPolyTime (fun x => mask (n x) (v x) (w x)) input fun x => encBitString (n x) := by
  have h : ComputableInPolyTime (fun z : ℕ × List Bool × List Bool =>
      BitString.listXor z.1 [z.2.1, z.2.2]) (encProd encUnary (encProd encBits encBits))
      encBits := by
    polytime
  exact dcomputableInPolyTime_ofList hn (h.comp (hn.prod (hv.prod hw)))

theorem double_polyTime : ComputableInPolyTime (fun n => 2 * n) encUnary encUnary := by
  realize_ppt

/-- The codec of messages and tags, and of digests and tags. -/
theorem message_isUniform :
    IsUniform encUnary encUnit (fun n => bitStrings (2 * n) n) fun n => encBitString (2 * n) :=
  isUniform_bitStrings double_polyTime .id'

theorem digest_isUniform :
    IsUniform encUnary encUnit (fun n => bitStrings n n) encBitString :=
  isUniform_bitStrings .id' .id'

theorem forger_isPPT : IsOraclePPTAlong (fun n => oracleLens (bitStrings (2 * n) n)) encUnary
    (fun n => encProd (encBitString (2 * n)) (encBitString n)) fun n => (forger n).main := by
  have hzero := dcomputableInPolyTime_ofList double_polyTime (.const [])
  exact (isOraclePPTAlong_query message_isUniform hzero).map
    ((hzero.comp (.sigmaFst _ _)).prod .snd)

theorem hash_polyTime : DComputableInPolyTime
    (fun y : Σ y : Σ n, BitString n, BitString (2 * y.1) => (hash y.1.1).hash y.1.2 y.2)
    (encSigma (encSigma encUnary encBitString) fun y => encBitString (2 * y.1))
    fun y => encBitString y.1.1 :=
  mask_polyTime ((ComputableInPolyTime.sigmaFst _ _).comp (.sigmaFst _ _))
    ((DComputableInPolyTime.snd (encB := encBitString)).comp (.sigmaFst _ _))
    (DComputableInPolyTime.snd (encB := fun y : Σ n, BitString n => encBitString (2 * y.1)))

/-- The reduction to the unforgeability of the short-message MAC is strict PPT in `n`. -/
theorem macReduction_isPPT : IsOraclePPTAlong (fun n => oracleLens (bitStrings n n)) encUnary
    (fun n => encProd (encBitString n) (encBitString n)) fun n =>
      (HashAndMac.macReduction (mac n) (hash n) (forger n)).main :=
  HashAndMac.isOraclePPTAlong_macReduction message_isUniform digest_isUniform
    (fun _ _ => rfl) (fun _ _ => rfl) forger_isPPT ComputableInPolyTime.id'.uniformBitString
    hash_polyTime

/-- The tagging algorithm is strict PPT in the key and the message. -/
theorem tag_isPPT : IsPPTOn (encSigma (encSigma encUnary encBitString) fun y => encBitString y.1)
    encBits fun z => encBitString z.1.1 <$> (mac z.1.1).tag z.1.2 z.2 :=
  (mask_polyTime ((ComputableInPolyTime.sigmaFst _ _).comp (.sigmaFst _ _))
    ((DComputableInPolyTime.snd (encB := encBitString)).comp (.sigmaFst _ _))
    (DComputableInPolyTime.snd (encB := fun y : Σ n, BitString n => encBitString y.1))).isPPTOn

/-- The reduction to the collision resistance of the hash is strict PPT in `n`. -/
theorem crReduction_isPPT : IsPPTOn (encSigma encUnary encBitString) encBits fun y =>
    encProd (encBitString (2 * y.1)) (encBitString (2 * y.1)) <$>
      HashAndMac.crReduction (mac y.1) (hash y.1) (forger y.1) y.2 := by
  exact HashAndMac.isPPTOn_crReduction message_isUniform (fun _ _ => rfl) forger_isPPT
    (encK := encBitString) ComputableInPolyTime.id'.uniformBitString tag_isPPT hash_polyTime

/-- The scheme is unforgeable against strict PPT forgers if the MAC is and the hash is collision
resistant against strict PPT finders. The efficiency hypotheses are discharged. -/
example := HashAndMac.secureAgainst_unforgeableAdvantage (mac := mac) (H := hash)
  message_isUniform digest_isUniform (fun _ _ => rfl) (fun _ _ => rfl)
  (encK := encBitString) (encKh := encBitString) ComputableInPolyTime.id'.uniformBitString
  tag_isPPT ComputableInPolyTime.id'.uniformBitString hash_polyTime

end VCVioFrontierTest.HashAndMac
