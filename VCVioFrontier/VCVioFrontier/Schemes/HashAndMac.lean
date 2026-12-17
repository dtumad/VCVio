/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.Schemes.HashAndMac
public import VCVioFrontier.OracleComp.OraclePPT

/-!
# The Hash-and-MAC reductions are strict PPT

`HashAndMac.unforgeableAdvantage_le` bounds a forger against the Hash-and-MAC scheme by a forger
against the short-message MAC (`HashAndMac.macReduction`) and a collision finder against the hash
(`HashAndMac.crReduction`). This file proves that both are strict PPT when the given forger is. The
statements are about the reductions as the security theorem names them.

The message, digest, key and tag types are functions of one encoded input `x`, such as a security
parameter, and so are the MAC, the hash family and the forger. The codecs `c` and `d` write the
tagging queries on messages and on digests as words. They must be uniform in `x` and write tags
alike.

## Main statements

* `HashAndMac.isOraclePPTAlong_macReduction`: the forger against the short-message MAC is strict
  PPT relative to its tagging oracle, if the hash and its key generation are efficient.
* `HashAndMac.isPPTOn_crReduction`: the collision finder is strict PPT in the input and the hash
  key, if the hash, the tagging algorithm and the key generation of the MAC are efficient.
-/

public section

open PFunctor OracleSpec OracleComp CollisionResistance Turing.MultiTapeTM Cslib.Probability
open VCVioFrontier

namespace HashAndMac

variable {X Op Op' : Type} [DecidableEq Op] [DecidableEq Op'] {M D K Kh T : X → Type}
  {input : X ↪ List Bool} {operation : Op ↪ List Bool} {operation' : Op' ↪ List Bool}
  {encM : ∀ x, M x ↪ List Bool} {encD : ∀ x, D x ↪ List Bool} {encK : ∀ x, K x ↪ List Bool}
  {encKh : ∀ x, Kh x ↪ List Bool} {encT : ∀ x, T x ↪ List Bool}
  {c : ∀ x, BoundedCodec Op (M x) fun _ => T x} {d : ∀ x, BoundedCodec Op' (D x) fun _ => T x}

/-- **The reduction to the short-message MAC is strict PPT.** It samples a hash key, runs the given
forger with each tagging query hashed, and hashes the forged message. -/
theorem isOraclePPTAlong_macReduction [Finite Op']
    (hc : BoundedCodec.IsUniform input operation c encM)
    (hd : BoundedCodec.IsUniform input operation' d encD)
    (hcT : ∀ x m, (c x).encodeReply m = encT x) (hdT : ∀ x m, (d x).encodeReply m = encT x)
    {mac : ∀ x, MacAlg ProbComp (D x) (K x) (T x)} {H : ∀ x, KeyedHashFamily (Kh x) (M x) (D x)}
    {adversary : ∀ x, (scheme (mac x) (H x)).UnforgeableAdversary}
    (hadversary : IsOraclePPTAlong (fun x => oracleLens (c x)) input
      (fun x => encProd (encM x) (encT x)) fun x => (adversary x).main)
    (hkeygen : IsPPTOn input encBits fun x => encKh x <$> (H x).keygen)
    (hhash : DComputableInPolyTime
      (fun y : Σ y : Σ x, Kh x, M y.1 => (H y.1.1).hash y.1.2 y.2)
      (encSigma (encSigma input encKh) fun y => encM y.1) fun y => encD y.1.1) :
    IsOraclePPTAlong (fun x => oracleLens (d x)) input (fun x => encProd (encD x) (encT x))
      fun x => (macReduction (mac x) (H x) (adversary x)).main := by
  have hfst := ComputableInPolyTime.sigmaFst input encKh
  have hrun := isOraclePPTAlong_mapLens_translateLens (f := fun y : Σ x, Kh x => (H y.1).hash y.2)
    (hc.comp hfst) (hd.comp hfst) (fun y m => (hdT y.1 _).trans (hcT y.1 m).symm)
    (hadversary.comp hfst) hhash
  have hforgery := DComputableInPolyTime.snd (input := encSigma input encKh)
    (encB := fun y => encProd (encM y.1) (encT y.1))
  have hdigest := hhash.comp (DComputableInPolyTime.sigmaMk (.sigmaFst _ _) hforgery.fst')
  refine ((isOraclePPTAlong_liftM hkeygen).bind (g := fun x s =>
    (fun z => ((H x).hash s z.1, z.2)) <$>
      (adversary x).main.mapLens (translateLens unifSpec ((H x).hash s)))
    (hrun.map (g := fun y z => ((H y.1).hash y.2 z.1, z.2))
      (encC := fun y => encProd (encD y.1) (encT y.1)) (hdigest.prod hforgery.snd'))).of_eq
        fun x => ?_
  simp [macReduction, map_eq_bind_pure_comp]

/-- **The collision finder is strict PPT.** Given the hash key, it samples a MAC key, runs the given
forger against the logged tagging algorithm, and searches the log for a message with the digest of
the forged one. -/
theorem isPPTOn_crReduction [∀ x, DecidableEq (M x)] [∀ x, DecidableEq (D x)]
    (hc : BoundedCodec.IsUniform input operation c encM)
    (hcT : ∀ x m, (c x).encodeReply m = encT x)
    {mac : ∀ x, MacAlg ProbComp (D x) (K x) (T x)} {H : ∀ x, KeyedHashFamily (Kh x) (M x) (D x)}
    {adversary : ∀ x, (scheme (mac x) (H x)).UnforgeableAdversary}
    (hadversary : IsOraclePPTAlong (fun x => oracleLens (c x)) input
      (fun x => encProd (encM x) (encT x)) fun x => (adversary x).main)
    (hkeygen : IsPPTOn input encBits fun x => encK x <$> (mac x).keygen)
    (htag : IsPPTOn (encSigma (encSigma input encK) fun y => encD y.1) encBits fun z =>
      encT z.1.1 <$> (mac z.1.1).tag z.1.2 z.2)
    (hhash : DComputableInPolyTime
      (fun y : Σ y : Σ x, Kh x, M y.1 => (H y.1.1).hash y.1.2 y.2)
      (encSigma (encSigma input encKh) fun y => encM y.1) fun y => encD y.1.1) :
    IsPPTOn (encSigma input encKh) encBits fun y =>
      encProd (encM y.1) (encM y.1) <$> crReduction (mac y.1) (H y.1) (adversary y.1) y.2 := by
  -- The context is the input `x`, the hash key and the sampled MAC key; a call extends it.
  let encY := encSigma input encKh
  let encZ := encSigma encY fun y => encK y.1
  let encW := encSigma encZ fun z => encM z.1.1
  have hzy := ComputableInPolyTime.sigmaFst encY fun y => encK y.1
  have hzx : ComputableInPolyTime (fun z => z.1.1) encZ input := (ComputableInPolyTime.sigmaFst
    input encKh).comp hzy
  have hwz := ComputableInPolyTime.sigmaFst encZ fun z => encM z.1.1
  have hdigest : DComputableInPolyTime (fun w : Σ z : Σ y : Σ x, Kh x, K y.1, M z.1.1 =>
      (H w.1.1.1).hash w.1.1.2 w.2) encW fun w => encD w.1.1.1 :=
    hhash.comp (DComputableInPolyTime.sigmaMk (hzy.comp hwz) .snd)
  have hcall : IsPPTOn encW encBits fun w => (c w.1.1.1).encodeReply w.2 <$>
      (mac w.1.1.1).tag w.1.2 ((H w.1.1.1).hash w.1.1.2 w.2) := by
    simp only [hcT]
    exact htag.preprocess (DComputableInPolyTime.sigmaMk (DComputableInPolyTime.sigmaMk
      (hzx.comp hwz) (DComputableInPolyTime.snd.comp hwz)) hdigest)
  have hfind := isOraclePPTAlong_collisionCandidate_runWithLoggedOracle (hc.comp hzx)
    (f := fun z : Σ y : Σ x, Kh x, K y.1 => (H z.1.1).hash z.1.2) (encD := fun z => encD z.1.1)
    (tag := fun z m => (mac z.1.1).tag z.2 ((H z.1.1).hash z.1.2 m)) (hadversary.comp hzx)
    hcall hdigest
  refine isOraclePPTAlong_coins_iff.mp ((IsOraclePPTAlong.bind ((isOraclePPTAlong_coins_iff.mpr
    hkeygen).comp (.sigmaFst input encKh)) (g := fun y k =>
      (fun z => QueryLog.collisionCandidate ((H y.1).hash y.2) z.1.1 z.2) <$>
        runWithLoggedOracle (QueryImpl.mk fun m => (mac y.1).tag k ((H y.1).hash y.2 m))
          (adversary y.1).main) hfind).of_eq fun y => ?_)
  simp [crReduction, map_eq_bind_pure_comp, MacAlg.runWithTaggingOracle_eq_runWithLoggedOracle,
    scheme]

end HashAndMac
