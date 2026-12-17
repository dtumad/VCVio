/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.Schemes.EncryptThenMac
public import VCVioFrontier.OracleComp.OraclePPT

/-!
# The CPA reduction of Encrypt-then-MAC is strict PPT

The chosen-ciphertext security of Encrypt-then-MAC rests on a CPA adversary against the encryption
scheme, `EncryptThenMac.cpaReduction`. It samples a MAC key and runs the given CCA adversary. It
forwards each challenge query and tags the ciphertext it receives, and it answers each decryption
query with `none`. This file proves that it is strict PPT when the given adversary is.

The message, ciphertext, tag and key types are functions of one encoded input `x`, such as a
security parameter. The codec `c` writes challenge queries of the CCA game, `d` its decryption
queries, and `e` the challenge queries of the CPA game.

## Main statements

* `EncryptThenMac.isOraclePPTAlong_cpaReduction`: the CPA adversary is strict PPT relative to its
  challenge oracle, if tagging and the key generation of the MAC are efficient.
-/

public section

open PFunctor OracleSpec OracleComp Turing.MultiTapeTM Cslib.Probability VCVioFrontier

namespace EncryptThenMac

variable {X Op Op' Ext : Type} [DecidableEq Op] [DecidableEq Op'] [DecidableEq Ext]
  {M C T Ke Km : X → Type} {input : X ↪ List Bool} {operation : Op ↪ List Bool}
  {operation' : Op' ↪ List Bool} {external : Ext ↪ List Bool} {encM : ∀ x, M x ↪ List Bool}
  {encC : ∀ x, C x ↪ List Bool} {encT : ∀ x, T x ↪ List Bool} {encK : ∀ x, Km x ↪ List Bool}
  {c : ∀ x, BoundedCodec Op (M x × M x) fun _ => Option (C x × T x)}
  {d : ∀ x, BoundedCodec Op' (C x × T x) fun _ => Option (M x)}
  {e : ∀ x, BoundedCodec Ext (M x × M x) fun _ => Option (C x)}
  {enc : ∀ x, SymmEncAlg ProbComp (M x) (Ke x) (C x)}
  {mac : ∀ x, MacAlg ProbComp (C x) (Km x) (T x)}

/-- The challenge oracle of the reduction is strict PPT in the MAC key and the challenge: it makes
one query and tags the ciphertext. -/
theorem isOraclePPTAlong_cpaChallengeImpl [Finite Ext]
    (he : BoundedCodec.IsUniform input external e fun x => encProd (encM x) (encM x))
    (heR : ∀ x m, (e x).encodeReply m = encSilentOption (encC x))
    (htag : IsPPTOn (encSigma (encSigma input encK) fun y => encC y.1) encBits fun z =>
      encT z.1.1 <$> (mac z.1.1).tag z.1.2 z.2) :
    IsOraclePPTAlong (X := Σ y : Σ x, Km x, M y.1 × M y.1) (fun z => oracleLens (e z.1.1))
      (encSigma (encSigma input encK) fun y => encProd (encM y.1) (encM y.1))
      (fun z => encSilentOption (encProd (encC z.1.1) (encT z.1.1)))
      fun z => cpaChallengeImpl (mac z.1.1) z.1.2 z.2 := by
  -- The context is the key `y` and the challenge, then the reply, then its ciphertext.
  let Z := Σ y : Σ x, Km x, M y.1 × M y.1
  let V := Σ z : Z, Option (C z.1.1)
  let encY := encSigma input encK
  let encZ := encSigma encY fun y => encProd (encM y.1) (encM y.1)
  let encV := encSigma encZ fun z => encSilentOption (encC z.1.1)
  have hzy := ComputableInPolyTime.sigmaFst encY fun y => encProd (encM y.1) (encM y.1)
  have hquery := isOraclePPTAlong_query
    (he.comp ((ComputableInPolyTime.sigmaFst input encK).comp hzy))
    (DComputableInPolyTime.snd (input := encY))
  simp only [heR] at hquery
  have hkey : ComputableInPolyTime (fun w : Σ v : V, C v.1.1.1 => w.1.1.1)
      (encSigma encV fun v => encC v.1.1.1) encY :=
    hzy.comp ((ComputableInPolyTime.sigmaFst _ _).comp (.sigmaFst _ _))
  have hct := DComputableInPolyTime.snd (input := encV) (encB := fun v => encC v.1.1.1)
  have htagged := (isOraclePPTAlong_liftM (c := fun w : Σ v : V, C v.1.1.1 => e w.1.1.1.1)
    (htag.preprocess (DComputableInPolyTime.sigmaMk (b := fun w => w.2)
      (encB := fun y => encC y.1) hkey hct))).map (encC := fun w : Σ v : V, C v.1.1.1 =>
         encSilentOption (encProd (encC w.1.1.1.1) (encT w.1.1.1.1)))
          (g := fun w t => some (w.2, t))
          ((hct.comp (.sigmaFst _ _)).prod .snd).some
  refine (hquery.bind (g := fun z c? => c?.elim (pure none) fun ct =>
    (fun t => some (ct, t)) <$> (liftM ((mac z.1.1).tag z.1.2 ct) : OracleComp _ _))
      (.optionElim (encC := fun v : V => encC v.1.1.1) (o := fun v => v.2)
        (n := fun _ => pure none) (s := fun v ct => (fun t => some (ct, t)) <$>
          (liftM ((mac v.1.1.1).tag v.1.1.2 ct) : OracleComp _ _))
        .snd (.pure (.const [] fun _ => rfl)) htagged)).of_eq fun z => bind_congr fun c? => ?_
  cases c? with
  | none => rfl
  | some ct => exact map_eq_bind_pure_comp _ _ _

/-- **The CPA reduction of Encrypt-then-MAC is strict PPT.** It samples a MAC key, runs the given
CCA adversary with its challenge queries forwarded and the returned ciphertexts tagged, and answers
each decryption query with `none`. -/
theorem isOraclePPTAlong_cpaReduction [Finite Ext]
    (hc : BoundedCodec.IsUniform input operation c fun x => encProd (encM x) (encM x))
    (hd : BoundedCodec.IsUniform input operation' d fun x => encProd (encC x) (encT x))
    (he : BoundedCodec.IsUniform input external e fun x => encProd (encM x) (encM x))
    (hcR : ∀ x m, (c x).encodeReply m = encSilentOption (encProd (encC x) (encT x)))
    (hdR : ∀ x m, (d x).encodeReply m = encSilentOption (encM x))
    (heR : ∀ x m, (e x).encodeReply m = encSilentOption (encC x))
    {adversary : ∀ x, (scheme (enc x) (mac x)).IND_CCA_Adversary} {encB : Bool ↪ List Bool}
    (hadversary : IsOraclePPTAlong (fun x => oracleLens₂ (c x) (d x)) input (fun _ => encB)
      adversary)
    (hkeygen : IsPPTOn input encBits fun x => encK x <$> (mac x).keygen)
    (htag : IsPPTOn (encSigma (encSigma input encK) fun y => encC y.1) encBits fun z =>
      encT z.1.1 <$> (mac z.1.1).tag z.1.2 z.2) :
    IsOraclePPTAlong (fun x => oracleLens (e x)) input (fun _ => encB) fun x =>
      cpaReduction (enc x) (mac x) (adversary x) := by
  have hfst := ComputableInPolyTime.sigmaFst input encK
  have hchallenge : IsOraclePPTAlong (X := Σ y : Σ x, Km x, M y.1 × M y.1)
      (fun z => oracleLens (e z.1.1))
      (encSigma (encSigma input encK) fun y => encProd (encM y.1) (encM y.1))
      (fun z => (c z.1.1).encodeReply z.2) fun z => cpaChallengeImpl (mac z.1.1) z.1.2 z.2 := by
    simp only [hcR]
    exact isOraclePPTAlong_cpaChallengeImpl he heR htag
  have hdecrypt : IsOraclePPTAlong (X := Σ y : Σ x, Km x, C y.1 × T y.1)
      (fun z => oracleLens (e z.1.1))
      (encSigma (encSigma input encK) fun y => encProd (encC y.1) (encT y.1))
      (fun z => (d z.1.1).encodeReply z.2) fun z => cpaDecryptImpl (M := M z.1.1) z.2 := by
    simp only [hdR]
    exact .pure (.const [] fun _ => rfl)
  have hrun := isOraclePPTAlong_simulateQ_add (W := fun y : Σ x, Km x => oracleLens (e y.1))
    (hc.comp hfst) (hd.comp hfst) (H := fun y => cpaChallengeImpl (mac y.1) y.2)
    (H' := fun _ => cpaDecryptImpl) (hadversary.comp hfst) hchallenge hdecrypt
  refine ((isOraclePPTAlong_liftM hkeygen).bind (g := fun x k => simulateQ
    (drawImplFree (oracleLens (e x)) (cpaChallengeImpl (mac x) k) +
      cpaDecryptImpl (M := M x) (C := C x) (T := T x)) (adversary x)) hrun).of_eq fun x => ?_
  refine bind_congr fun k => congrArg (fun H => simulateQ (H + cpaDecryptImpl) (adversary x)) ?_
  ext t : 1
  rcases t with n | mm <;> rfl

end EncryptThenMac
