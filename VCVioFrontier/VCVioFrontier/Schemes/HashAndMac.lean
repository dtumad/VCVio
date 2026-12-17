/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.Asymptotics.Security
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
* `HashAndMac.secureAgainst_unforgeableAdvantage`: the scheme is unforgeable against strict PPT
  forgers, if the MAC is and the hash is collision resistant against strict PPT finders.
-/

public section

open PFunctor OracleSpec OracleComp CollisionResistance Turing.MultiTapeTM Cslib.Probability
open VCVioFrontier

namespace HashAndMac

section Certificates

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

end Certificates

section Asymptotic

variable {Op Op' : Type} [DecidableEq Op] [DecidableEq Op'] {M D K Kh T : ℕ → Type}
  {operation : Op ↪ List Bool} {operation' : Op' ↪ List Bool}
  {encM : ∀ n, M n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool} {encK : ∀ n, K n ↪ List Bool}
  {encKh : ∀ n, Kh n ↪ List Bool} {encT : ∀ n, T n ↪ List Bool}
  {c : ∀ n, BoundedCodec Op (M n) fun _ => T n} {d : ∀ n, BoundedCodec Op' (D n) fun _ => T n}

/-- **Hash-and-MAC is unforgeable against strict PPT forgers**, if the short-message MAC is
unforgeable against strict PPT forgers and the hash is collision resistant against strict PPT
finders. The hypotheses on the MAC and the hash are that their algorithms are efficient. -/
theorem secureAgainst_unforgeableAdvantage [Finite Op'] [∀ n, DecidableEq (M n)]
    [∀ n, DecidableEq (D n)]
    (hc : BoundedCodec.IsUniform encUnary operation c encM)
    (hd : BoundedCodec.IsUniform encUnary operation' d encD)
    (hcT : ∀ n m, (c n).encodeReply m = encT n) (hdT : ∀ n m, (d n).encodeReply m = encT n)
    {mac : ∀ n, MacAlg ProbComp (D n) (K n) (T n)} {H : ∀ n, KeyedHashFamily (Kh n) (M n) (D n)}
    (hmacKeygen : IsPPTOn encUnary encBits fun n => encK n <$> (mac n).keygen)
    (htag : IsPPTOn (encSigma (encSigma encUnary encK) fun y => encD y.1) encBits fun z =>
      encT z.1.1 <$> (mac z.1.1).tag z.1.2 z.2)
    (hhashKeygen : IsPPTOn encUnary encBits fun n => encKh n <$> (H n).keygen)
    (hhash : DComputableInPolyTime
      (fun y : Σ y : Σ n, Kh n, M y.1 => (H y.1.1).hash y.1.2 y.2)
      (encSigma (encSigma encUnary encKh) fun y => encM y.1) fun y => encD y.1.1)
    (hmac : SecurityGame.secureAgainst
      ⟨fun (A : ∀ n, (mac n).UnforgeableAdversary) n =>
        MacAlg.unforgeableAdvantage ProbCompRuntime.probComp (A n)⟩
      fun A => IsOraclePPTAlong (fun n => oracleLens (d n)) encUnary
        (fun n => encProd (encD n) (encT n)) fun n => (A n).main)
    (hcr : SecurityGame.secureAgainst
      ⟨fun (A : ∀ n, KeyedCRAdversary (Kh n) (M n)) n => keyedCRAdvantage (H n) (A n)⟩
      fun A => IsPPTOn (encSigma encUnary encKh) encBits fun y =>
        encProd (encM y.1) (encM y.1) <$> A y.1 y.2) :
    SecurityGame.secureAgainst
      ⟨fun (A : ∀ n, (scheme (mac n) (H n)).UnforgeableAdversary) n =>
        MacAlg.unforgeableAdvantage ProbCompRuntime.probComp (A n)⟩
      fun A => IsOraclePPTAlong (fun n => oracleLens (c n)) encUnary
        (fun n => encProd (encM n) (encT n)) fun n => (A n).main := fun A hA =>
  negligible_of_le (fun n => unforgeableAdvantage_le (mac n) (H n) (A n))
    (negligible_add
      (hmac (fun n => macReduction (mac n) (H n) (A n))
        (isOraclePPTAlong_macReduction hc hd hcT hdT hA hhashKeygen hhash))
      (hcr (fun n => crReduction (mac n) (H n) (A n))
        (isPPTOn_crReduction hc hcT hA hmacKeygen htag hhash)))

end Asymptotic

end HashAndMac
