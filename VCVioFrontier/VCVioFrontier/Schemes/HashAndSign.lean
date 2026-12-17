/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.Asymptotics.Security
public import VCVio.Schemes.HashAndSign
public import VCVioFrontier.OracleComp.OraclePPT

/-!
# The Hash-and-Sign reductions are strict PPT

`HashAndSign.unforgeableAdvantage_le` and `HashAndSign.strongUnforgeableAdvantage_le` bound a forger
against the Hash-and-Sign scheme by a forger against the short-message scheme and a collision finder
against the hash. The two forgers unfold to `HashAndSign.reductionMain`, and the two collision
finders to `HashAndSign.crReductionMain`. This file proves that both programs are strict PPT when
the given forger is.

The types, the algorithms and the forger are functions of one encoded input `x`, such as a security
parameter. The codecs `c` and `d` write the signing queries on messages and on digests as words.
They must be uniform in `x` and write signatures alike.

## Main statements

* `HashAndSign.isOraclePPTAlong_reductionMain`: the forger against the short-message scheme is
  strict PPT relative to its signing oracle, if the hash and its key generation are efficient.
* `HashAndSign.isPPTOn_crReductionMain`: the collision finder is strict PPT in the input and the
  hash key, if the hash, the signing algorithm and the key generation of the signature scheme are
  efficient.
* `HashAndSign.secureAgainst_unforgeableAdvantage`: the scheme is unforgeable against strict PPT
  forgers, if the short-message scheme is and the hash is collision resistant against strict PPT
  finders.
-/

public section

open PFunctor OracleSpec OracleComp CollisionResistance Turing.MultiTapeTM Cslib.Probability
open VCVioFrontier

namespace HashAndSign

section Certificates

variable {X Op Op' : Type} [DecidableEq Op] [DecidableEq Op'] {M D PK SK Kh S : X → Type}
  {input : X ↪ List Bool} {operation : Op ↪ List Bool} {operation' : Op' ↪ List Bool}
  {encM : ∀ x, M x ↪ List Bool} {encD : ∀ x, D x ↪ List Bool} {encPK : ∀ x, PK x ↪ List Bool}
  {encSK : ∀ x, SK x ↪ List Bool} {encKh : ∀ x, Kh x ↪ List Bool} {encS : ∀ x, S x ↪ List Bool}
  {c : ∀ x, BoundedCodec Op (M x) fun _ => S x} {d : ∀ x, BoundedCodec Op' (D x) fun _ => S x}

/-- **The reduction to the short-message scheme is strict PPT.** Given the public key, it samples a
hash key, runs the given forger with each signing query hashed, and hashes the forged message. At
`main := (adversary x).main` this covers `sigReduction` and `strongSigReduction`. -/
theorem isOraclePPTAlong_reductionMain [Finite Op']
    (hc : BoundedCodec.IsUniform input operation c encM)
    (hd : BoundedCodec.IsUniform input operation' d encD)
    (hcS : ∀ x m, (c x).encodeReply m = encS x) (hdS : ∀ x m, (d x).encodeReply m = encS x)
    {H : ∀ x, KeyedHashFamily (Kh x) (M x) (D x)}
    {main : ∀ x, PK x × Kh x → OracleComp (unifSpec + (M x →ₒ S x)) (M x × S x)}
    (hmain : IsOraclePPTAlong (X := Σ x, PK x × Kh x) (fun y => oracleLens (c y.1))
      (encSigma input fun x => encProd (encPK x) (encKh x))
      (fun y => encProd (encM y.1) (encS y.1)) fun y => main y.1 y.2)
    (hkeygen : IsPPTOn input encBits fun x => encKh x <$> (H x).keygen)
    (hhash : DComputableInPolyTime
      (fun y : Σ y : Σ x, Kh x, M y.1 => (H y.1.1).hash y.1.2 y.2)
      (encSigma (encSigma input encKh) fun y => encM y.1) fun y => encD y.1.1) :
    IsOraclePPTAlong (X := Σ x, PK x) (fun y => oracleLens (d y.1)) (encSigma input encPK)
      (fun y => encProd (encD y.1) (encS y.1)) fun y => reductionMain (H y.1) (main y.1) y.2 := by
  -- The context is the input `x`, the public key and the sampled hash key.
  let encY := encSigma input encPK
  let encZ := encSigma encY fun y => encKh y.1
  have hyx := ComputableInPolyTime.sigmaFst input encPK
  have hzy := ComputableInPolyTime.sigmaFst encY fun y => encKh y.1
  have hzx : ComputableInPolyTime (fun z => z.1.1) encZ input := hyx.comp hzy
  have hs := DComputableInPolyTime.snd (input := encY) (encB := fun y => encKh y.1)
  have hhash' : DComputableInPolyTime (fun w : Σ z : Σ y : Σ x, PK x, Kh y.1, M z.1.1 =>
      (H w.1.1.1).hash w.1.2 w.2) (encSigma encZ fun z => encM z.1.1) fun w => encD w.1.1.1 :=
    hhash.comp (DComputableInPolyTime.sigmaMk (DComputableInPolyTime.sigmaMk
      (hzx.comp (.sigmaFst _ _)) (hs.comp (.sigmaFst _ _))) .snd)
  have hpk := (DComputableInPolyTime.snd (input := input) (encB := encPK)).comp hzy
  have hrun := isOraclePPTAlong_mapLens_translateLens
    (f := fun z : Σ y : Σ x, PK x, Kh y.1 => (H z.1.1).hash z.2)
    (hc.comp hzx) (hd.comp hzx) (fun z m => (hdS z.1.1 _).trans (hcS z.1.1 m).symm)
    (hmain.comp (DComputableInPolyTime.sigmaMk hzx (hpk.prod hs))) hhash'
  have hforgery := DComputableInPolyTime.snd (input := encZ)
    (encB := fun z => encProd (encM z.1.1) (encS z.1.1))
  have hdigest := hhash'.comp (DComputableInPolyTime.sigmaMk (.sigmaFst _ _) hforgery.fst')
  refine ((isOraclePPTAlong_liftM (hkeygen.preprocess hyx)).bind (g := fun y s =>
    (fun z => ((H y.1).hash s z.1, z.2)) <$>
      (main y.1 (y.2, s)).mapLens (translateLens unifSpec ((H y.1).hash s)))
    (hrun.map (g := fun z r => ((H z.1.1).hash z.2 r.1, r.2))
      (encC := fun z => encProd (encD z.1.1) (encS z.1.1)) (hdigest.prod hforgery.snd'))).of_eq
        fun y => ?_
  simp [reductionMain, map_eq_bind_pure_comp]

/-- **The collision finder is strict PPT.** Given the hash key, it samples a key pair, runs the
given forger against the logged signing algorithm, and searches the log for a message with the
digest of the forged one. At `main := (adversary x).main` this covers `crReduction` and
`strongCRReduction`. -/
theorem isPPTOn_crReductionMain [∀ x, DecidableEq (M x)] [∀ x, DecidableEq (D x)]
    (hc : BoundedCodec.IsUniform input operation c encM)
    (hcS : ∀ x m, (c x).encodeReply m = encS x)
    {sig : ∀ x, SignatureAlg ProbComp (D x) (PK x) (SK x) (S x)}
    {H : ∀ x, KeyedHashFamily (Kh x) (M x) (D x)}
    {main : ∀ x, PK x × Kh x → OracleComp (unifSpec + (M x →ₒ S x)) (M x × S x)}
    (hmain : IsOraclePPTAlong (X := Σ x, PK x × Kh x) (fun y => oracleLens (c y.1))
      (encSigma input fun x => encProd (encPK x) (encKh x))
      (fun y => encProd (encM y.1) (encS y.1)) fun y => main y.1 y.2)
    (hkeygen : IsPPTOn input encBits fun x => encProd (encPK x) (encSK x) <$> (sig x).keygen)
    (hsign : IsPPTOn (encSigma (encSigma input fun x => encProd (encPK x) (encSK x))
      fun y => encD y.1) encBits fun z =>
        encS z.1.1 <$> (sig z.1.1).sign z.1.2.1 z.1.2.2 z.2)
    (hhash : DComputableInPolyTime
      (fun y : Σ y : Σ x, Kh x, M y.1 => (H y.1.1).hash y.1.2 y.2)
      (encSigma (encSigma input encKh) fun y => encM y.1) fun y => encD y.1.1) :
    IsPPTOn (encSigma input encKh) encBits fun y =>
      encProd (encM y.1) (encM y.1) <$> crReductionMain (sig y.1) (H y.1) (main y.1) y.2 := by
  -- The context is the input `x`, the hash key and the sampled key pair; a call extends it.
  let encY := encSigma input encKh
  let encKey := fun y : Σ x, Kh x => encProd (encPK y.1) (encSK y.1)
  let encZ := encSigma encY encKey
  let encW := encSigma encZ fun z => encM z.1.1
  have hzy := ComputableInPolyTime.sigmaFst encY encKey
  have hzx : ComputableInPolyTime (fun z => z.1.1) encZ input := (ComputableInPolyTime.sigmaFst
    input encKh).comp hzy
  have hwz := ComputableInPolyTime.sigmaFst encZ fun z => encM z.1.1
  have hkey := DComputableInPolyTime.snd (input := encY) (encB := encKey)
  have hs := (DComputableInPolyTime.snd (input := input) (encB := encKh)).comp hzy
  have hdigest : DComputableInPolyTime (fun w : Σ z : Σ y : Σ x, Kh x, PK y.1 × SK y.1, M z.1.1 =>
      (H w.1.1.1).hash w.1.1.2 w.2) encW fun w => encD w.1.1.1 :=
    hhash.comp (DComputableInPolyTime.sigmaMk (hzy.comp hwz) .snd)
  have hcall : IsPPTOn encW encBits fun w => (c w.1.1.1).encodeReply w.2 <$>
      (sig w.1.1.1).sign w.1.2.1 w.1.2.2 ((H w.1.1.1).hash w.1.1.2 w.2) := by
    simp only [hcS]
    exact hsign.preprocess (DComputableInPolyTime.sigmaMk (DComputableInPolyTime.sigmaMk
      (hzx.comp hwz) (hkey.comp hwz)) hdigest)
  have hfind := isOraclePPTAlong_collisionCandidate_runWithLoggedOracle (hc.comp hzx)
    (f := fun z : Σ y : Σ x, Kh x, PK y.1 × SK y.1 => (H z.1.1).hash z.1.2)
    (encD := fun z => encD z.1.1)
    (tag := fun z m => (sig z.1.1).sign z.2.1 z.2.2 ((H z.1.1).hash z.1.2 m))
    (hmain.comp (DComputableInPolyTime.sigmaMk hzx (hkey.fst'.prod hs))) hcall hdigest
  refine isOraclePPTAlong_coins_iff.mp ((IsOraclePPTAlong.bind ((isOraclePPTAlong_coins_iff.mpr
    hkeygen).comp (.sigmaFst input encKh)) (g := fun y k =>
      (fun z => QueryLog.collisionCandidate ((H y.1).hash y.2) z.1.1 z.2) <$>
        runWithLoggedOracle (QueryImpl.mk fun m => (sig y.1).sign k.1 k.2 ((H y.1).hash y.2 m))
          (main y.1 (k.1, y.2))) hfind).of_eq fun y => ?_)
  simp [crReductionMain, map_eq_bind_pure_comp,
    SignatureAlg.runWithSigningOracle_eq_runWithLoggedOracle, scheme]

end Certificates

section Asymptotic

variable {Op Op' : Type} [DecidableEq Op] [DecidableEq Op'] {M D PK SK Kh S : ℕ → Type}
  {operation : Op ↪ List Bool} {operation' : Op' ↪ List Bool}
  {encM : ∀ n, M n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool} {encPK : ∀ n, PK n ↪ List Bool}
  {encSK : ∀ n, SK n ↪ List Bool} {encKh : ∀ n, Kh n ↪ List Bool} {encS : ∀ n, S n ↪ List Bool}
  {c : ∀ n, BoundedCodec Op (M n) fun _ => S n} {d : ∀ n, BoundedCodec Op' (D n) fun _ => S n}

/-- **Hash-and-Sign is unforgeable against strict PPT forgers**, if the short-message scheme is
unforgeable against strict PPT forgers and the hash is collision resistant against strict PPT
finders. The hypotheses on the signature scheme and the hash are that their algorithms are
efficient. -/
theorem secureAgainst_unforgeableAdvantage [Finite Op'] [∀ n, DecidableEq (M n)]
    [∀ n, DecidableEq (D n)]
    (hc : BoundedCodec.IsUniform encUnary operation c encM)
    (hd : BoundedCodec.IsUniform encUnary operation' d encD)
    (hcS : ∀ n m, (c n).encodeReply m = encS n) (hdS : ∀ n m, (d n).encodeReply m = encS n)
    {sig : ∀ n, SignatureAlg ProbComp (D n) (PK n) (SK n) (S n)}
    {H : ∀ n, KeyedHashFamily (Kh n) (M n) (D n)}
    (hsigKeygen : IsPPTOn encUnary encBits fun n =>
      encProd (encPK n) (encSK n) <$> (sig n).keygen)
    (hsign : IsPPTOn (encSigma (encSigma encUnary fun n => encProd (encPK n) (encSK n))
      fun y => encD y.1) encBits fun z =>
        encS z.1.1 <$> (sig z.1.1).sign z.1.2.1 z.1.2.2 z.2)
    (hhashKeygen : IsPPTOn encUnary encBits fun n => encKh n <$> (H n).keygen)
    (hhash : DComputableInPolyTime
      (fun y : Σ y : Σ n, Kh n, M y.1 => (H y.1.1).hash y.1.2 y.2)
      (encSigma (encSigma encUnary encKh) fun y => encM y.1) fun y => encD y.1.1)
    (hsig : SecurityGame.secureAgainst
      ⟨fun (A : ∀ n, (sig n).UnforgeableAdversary) n =>
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp (A n)⟩
      fun A => IsOraclePPTAlong (X := Σ n, PK n) (fun y => oracleLens (d y.1))
        (encSigma encUnary encPK) (fun y => encProd (encD y.1) (encS y.1))
        fun y => (A y.1).main y.2)
    (hcr : SecurityGame.secureAgainst
      ⟨fun (A : ∀ n, KeyedCRAdversary (Kh n) (M n)) n => keyedCRAdvantage (H n) (A n)⟩
      fun A => IsPPTOn (encSigma encUnary encKh) encBits fun y =>
        encProd (encM y.1) (encM y.1) <$> A y.1 y.2) :
    SecurityGame.secureAgainst
      ⟨fun (A : ∀ n, (scheme (sig n) (H n)).UnforgeableAdversary) n =>
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp (A n)⟩
      fun A => IsOraclePPTAlong (X := Σ n, PK n × Kh n) (fun y => oracleLens (c y.1))
        (encSigma encUnary fun n => encProd (encPK n) (encKh n))
        (fun y => encProd (encM y.1) (encS y.1)) fun y => (A y.1).main y.2 := fun A hA =>
  negligible_of_le (fun n => unforgeableAdvantage_le (sig n) (H n) (A n))
    (negligible_add
      (hsig (fun n => sigReduction (sig n) (H n) (A n))
        (isOraclePPTAlong_reductionMain hc hd hcS hdS (main := fun n => (A n).main) hA
          hhashKeygen hhash))
      (hcr (fun n => crReduction (sig n) (H n) (A n))
        (isPPTOn_crReductionMain hc hcS (main := fun n => (A n).main) hA hsigKeygen hsign hhash)))

end Asymptotic

end HashAndSign
