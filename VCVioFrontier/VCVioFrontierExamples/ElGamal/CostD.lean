/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Sampling

public import PolyFunFrontier.IPFunctor.Scoped.CostD.Realization
public import VCVioFrontierExamples.ElGamal.Reduction
import PolyFun.IPFunctor.Scoped.CostD.Unfold

/-!
# The one-time ElGamal reduction as a term of the cost language D

`ddhReduction_isPPT_of_costD` proves that the one-time DDH reduction `ddhReduction` is strict PPT by
writing its request tree `reductionSource` as a term of PolyFun's cost language D and applying D's
realization theorem, `IPFunctor.CostD.isPPTOn_den_of_costUnder_le`. `ddhReduction_isPPT` proves the
same statement by a derivation that follows `reductionSource`.

The ground `CostDReduction.ground` has four codes: a DDH input, a security parameter, a word and a
bit, encoded by `encDDHInput`, in unary, as themselves and as one bit (`CostDReduction.enc`). The
effect `CostDReduction.effect` has one call for each request of `reductionSource`, at first-order
arities that match the payloads and answers of `runRequest`: message selection from `n × bits` to
`(bits × bits) × bits`, the coin from `unit` to `bool`, and the guess from `n × (bits × bits)` to
`bool`. At these arities the handler `CostDReduction.handler` is the adversary's two stages and a
fair bit, and the certificates of its calls are the adversary's own and `isPPTOn_uniform_bool`. A
bit is a ground value rather than `unit + unit`, since the term compares bits with a primitive and
never branches on one.

The primitives read the security parameter and the public key from the input, compute the
challenge ciphertext from the input, the chosen messages and the bit, and compare two bits. The
term `CostDReduction.term` binds the three calls with `letE`, builds their arguments with `pair`
and `snd`, and compares the coin with the guess. It does not read the counter of D's input, so the
input `(0, x)` of the realization theorem is prepared from the DDH input `x` in polynomial time.

A primitive is priced at the length of its encoded result (`CostDReduction.price`), and a call is
charged the largest length of an encoded answer the handler can give (`CostDReduction.charge`), so
the hypotheses of the realization theorem on the lengths of results and answers hold with the
constant `0`. Over the answers the handler can give, the term then costs the length of the security
parameter twice, those of the public key, the adversary's selection and the challenge, and six for
the three steps, the two bits and the comparison. Each length is polynomial in that of the input,
by the polynomial-time facts of the primitives and, for the selection, by
`Cslib.Probability.IsPPTOn.length_le`.

## Implementation notes

The left side of `IPFunctor.CostD.costUnder_tick_bind` keys `simp` on the implicit type argument
`P.A` of `Sum.elim`. The interface `(effect F).toPFunctor` is reducible, so in the cost of `term`
that argument reduces to the type of positions and the keys differ. The proof therefore rewrites
with the lemma at `(P := (effect F).toPFunctor)`, and the same holds for the companion
`costUnder_call_bind` here. Marking that argument `no_index`, as `PFunctor.FreeM.liftM_lift'` does
for the value type of `FreeM.liftM_lift`, would let both rewrite at any interface.

`Tm.eval` and `Tm.den` of `term` reach explicit binds by `simp` with the unfolding lemmas of
`Tm.eval` and `Tm.den` and the equation lemmas of `IPFunctor.CostD.Val.toData`,
`IPFunctor.CostD.Val.ofData`, `IPFunctor.CostD.counterEnv` and
`IPFunctor.ScopedSignature.Env.cons`. These four are not `@[simp]`, so both proofs pass them
explicitly.
-/

public section

namespace VCVioFrontier.ElGamal

open IPFunctor IPFunctor.CostD PFunctor Turing.MultiTapeTM Cslib.Crypto
open Cslib.Probability (IsPPTOn isPPTOn_uniform_bool)
open scoped PrimeOrderGroupFamily

namespace CostDReduction

/-! ## Ground data, primitives and calls -/

/-- The ground codes: a DDH input, a security parameter, a word and a bit. -/
inductive Code : Type
  /-- A DDH input. -/
  | input
  /-- A security parameter. -/
  | n
  /-- A word. -/
  | bits
  /-- A bit. -/
  | bool

variable (F : PrimeOrderGroupFamily)

/-- The values of each ground code. -/
abbrev Code.den : Code → Type
  | .input => F.DDHInput
  | .n => ℕ
  | .bits => List Bool
  | .bool => Bool

/-- The arity of the adversary's first answer: both messages and the saved state. -/
abbrev choiceArity : FOTy Code := .prod (.prod (.base .bits) (.base .bits)) (.base .bits)

/-- The primitives. -/
inductive Prim : FOTy Code → FOTy Code → Type
  /-- The security parameter of a DDH input. -/
  | secParam : Prim (.base .input) (.base .n)
  /-- The public key that message selection reads. -/
  | publicKey : Prim (.base .input) (.base .bits)
  /-- The challenge ciphertext of the chosen messages under a bit. -/
  | challenge : Prim (.prod (.base .input) (.prod choiceArity (.base .bool))) (.base .bits)
  /-- The equality test of two bits. -/
  | eq : Prim (.prod (.base .bool) (.base .bool)) (.base .bool)

/-- What each primitive computes. -/
def Prim.apply : {a b : FOTy Code} → Prim a b → a.den (Code.den F) → b.den (Code.den F)
  | _, _, .secParam, x => x.secParam
  | _, _, .publicKey, x => ElGamal.publicKey F x
  | _, _, .challenge, p => ElGamal.challenge F p.1 p.2.1 p.2.2
  | _, _, .eq, p => p.1 == p.2

/-- The ground of the reduction. -/
abbrev ground : Ground.{0} where
  G := Code
  den := Code.den F
  Prim := Prim
  apply := Prim.apply F

/-- The encodings of the ground codes. -/
def enc : (g : Code) → Code.den F g ↪ List Bool
  | .input => F.encDDHInput
  | .n => encUnary
  | .bits => encBits
  | .bool => encBool

/-- The calls, one for each request of `reductionSource`. -/
inductive Op : Type
  /-- Message selection. -/
  | choose
  /-- The challenge bit. -/
  | coin
  /-- The guess. -/
  | guess

/-- The arities of the calls: the parameter and public key to both messages and the saved state,
nothing to a bit, and the parameter, saved state and ciphertext to a bit. -/
abbrev effect : Effect (ground F) where
  E := Op
  dom
    | .choose => .prod (.base .n) (.base .bits)
    | .coin => .unit
    | .guess => .prod (.base .n) (.prod (.base .bits) (.base .bits))
  cod
    | .choose => choiceArity
    | .coin | .guess => .base .bool

/-- The adversary's stages answer its calls, and a fair bit answers the coin. -/
noncomputable def handler (adv : Encryption.WordAdversary) :
    Handler Cslib.ProbComp (effect F).toPFunctor where
  toFun
    | ⟨.choose, x⟩ => adv.choose x.1 x.2
    | ⟨.coin, _⟩ => Cslib.ProbComp.uniform Bool
    | ⟨.guess, x⟩ => adv.guess x.1 x.2.1 x.2.2

/-- The reduction as a term: choose on the parameter and public key, flip the coin, guess on the
parameter, the saved state and the challenge, and compare the guess with the coin. -/
def term : Tm (effect F) [.nat, .base .input] (.base .bool) :=
  Tm.letE (Tm.query Op.choose (Tm.pair
      (Tm.prim (B := ground F) Prim.secParam (Tm.var (.succ .zero)))
      (Tm.prim (B := ground F) Prim.publicKey (Tm.var (.succ .zero)))))
    (Tm.letE (Tm.query Op.coin Tm.unit)
      (Tm.letE (Tm.query Op.guess (Tm.pair
          (Tm.prim (B := ground F) Prim.secParam (Tm.var (.succ (.succ (.succ .zero)))))
          (Tm.pair (Tm.snd (Tm.var (.succ .zero)))
            (Tm.prim (B := ground F) Prim.challenge (Tm.pair (Tm.var (.succ (.succ (.succ .zero))))
              (Tm.pair (Tm.var (.succ .zero)) (Tm.var .zero)))))))
        (Tm.prim (B := ground F) Prim.eq (Tm.pair (Tm.var (.succ .zero)) (Tm.var .zero)))))

/-- A step costs one unit and a primitive the length of its encoded result. -/
def price : Price (ground F) ℕ∞ :=
  ⟨1, fun {_ b} p x => ((encData (B := ground F) (enc F) b ((ground F).apply p x)).length : ℕ∞)⟩

/-- A call is charged the largest length of an encoded answer the handler can give. -/
noncomputable def charge (adv : Encryption.WordAdversary)
    (x : (effect F).toPFunctor.A) : ℕ∞ :=
  ⨆ y ∈ (Cslib.ProbComp.eval (handler F adv x)).support,
    ((encData (B := ground F) (enc F) ((effect F).cod x.1) y).length : ℕ∞)

/-- An encoded answer the handler can give is at most as long as the charge of its call. -/
private theorem length_le_charge {adv : Encryption.WordAdversary} (x : (effect F).toPFunctor.A)
    (y : (effect F).toPFunctor.B x) (hy : y ∈ (Cslib.ProbComp.eval (handler F adv x)).support) :
    ((encData (B := ground F) (enc F) ((effect F).cod x.1) y).length : ℕ∞) ≤ charge F adv x :=
  le_iSup₂ (f := fun y (_ : y ∈ (Cslib.ProbComp.eval (handler F adv x)).support) =>
    ((encData (B := ground F) (enc F) ((effect F).cod x.1) y).length : ℕ∞)) y hy

/-- The term is in D's first-order fragment. -/
private theorem term_firstOrder : (term F).FirstOrder :=
  .letE (FOTy.firstOrder_toTy _) (.query _ (.pair (.prim _ (.var _)) (.prim _ (.var _))))
    (.letE (FOTy.firstOrder_toTy _) (.query _ .unit)
      (.letE (FOTy.firstOrder_toTy _) (.query _ (.pair (.prim _ (.var _))
          (.pair (.snd (.var _)) (.prim _ (.pair (.var _) (.pair (.var _) (.var _)))))))
        (.prim _ (.pair (.var _) (.var _)))))

/-- Each primitive is polynomial-time. -/
private theorem prim_polyTime : ∀ {a b : FOTy Code} (p : Prim a b),
    ComputableInPolyTime ((ground F).apply p) (encData (B := ground F) (enc F) a)
      (encData (B := ground F) (enc F) b)
  | _, _, .secParam => show ComputableInPolyTime (fun x : F.DDHInput => x.secParam) F.encDDHInput
      encUnary by fun_prop
  | _, _, .publicKey => show ComputableInPolyTime (publicKey F) F.encDDHInput encBits by
      unfold publicKey; fun_prop
  | _, _, .challenge => show ComputableInPolyTime
      (fun p : F.DDHInput × Encryption.ChoiceOut (List Bool) × Bool => challenge F p.1 p.2.1 p.2.2)
      (encPair F.encDDHInput (encPair (Encryption.encChoiceOut encBits) encBool)) encBits by
      unfold challenge oneTimeChoice; fun_prop
  | _, _, .eq => show ComputableInPolyTime (fun p : Bool × Bool => p.1 == p.2)
      (encPair encBool encBool) encBool by fun_prop

/-- The handler is strict PPT at each call. -/
private theorem handler_isPPTOn {adv : Encryption.WordAdversary} (hA : adv.IsPPT) : ∀ e : Op,
    IsPPTOn (encData (B := ground F) (enc F) ((effect F).dom e))
      (encData (B := ground F) (enc F) ((effect F).cod e)) fun x => handler F adv ⟨e, x⟩
  | .choose => hA.choose.on
  | .coin => isPPTOn_uniform_bool encUnit
  | .guess => hA.guess

/-! ## The cost of the term -/

/-- A call followed by `f` costs its charge and, at the worst allowed answer, `f`. -/
private theorem costUnder_call_bind {P : PFunctor.{0, 0}} {α : Type} (q : P.A → ℕ∞)
    (allows : (x : P.A) → P.B x → Prop) (a : P.A) (f : P.B a → PFunctor.FreeM (Ticked P ℕ∞) α) :
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (call a >>= f) =
      q a + ⨆ y, ⨆ (_ : allows a y), FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (f y) := by
  rw [call, ← FreeM.bind_eq_bind, ← FreeM.liftBind_eq, FreeM.costUnder_liftBind, Sum.elim_inl]
  exact congrArg (q a + ·) <| iSup_congr fun y =>
    iSup_congr_Prop (allowsLeft_inl allows a y) fun _ => rfl

/-- Over the answers the handler can give, the term costs the security parameter twice, the public
key, the charge of message selection, the challenge, three steps, the charges of the coin and the
guess and the comparison. -/
private theorem costUnder_eval_le {adv : Encryption.WordAdversary} (p : ℕ × F.DDHInput)
    {Qc Ch : ℕ} (hc : charge F adv ⟨Op.choose, (p.2.secParam, publicKey F p.2)⟩ ≤ Qc)
    (hch : ∀ c ∈ (Cslib.ProbComp.eval (adv.choose p.2.secParam (publicKey F p.2))).support,
      ∀ b, (challenge F p.2 c b).length ≤ Ch) :
    FreeM.costUnder (Sum.elim (charge F adv) id)
        (allowsLeft fun x y => y ∈ (Cslib.ProbComp.eval (handler F adv x)).support)
        ((term F).eval (price F) (counterEnv p.1 p.2)) ≤
      ((2 * p.2.secParam + (publicKey F p.2).length + Qc + Ch + 6 : ℕ) : ℕ∞) := by
  have hsec : (price F).prim Prim.secParam p.2 = p.2.secParam := by
    simp [price, encData, enc, Prim.apply]
  have hcoin : charge F adv ⟨Op.coin, PUnit.unit⟩ ≤ 1 :=
    iSup₂_le fun _ _ => by simp [encData, enc]
  have hguess (x) : charge F adv ⟨Op.guess, x⟩ ≤ 1 := iSup₂_le fun _ _ => by simp [encData, enc]
  simp only [term, Tm.eval_letE, Tm.eval_query, Tm.eval_pair, Tm.eval_prim, Tm.eval_var,
    Tm.eval_snd, Tm.eval_unit, bind_assoc, pure_bind, Val.toData, Val.ofData, counterEnv,
    ScopedSignature.Env.cons, costUnder_tick_bind (P := (effect F).toPFunctor),
    costUnder_call_bind (P := (effect F).toPFunctor)]
  calc _ ≤ (p.2.secParam : ℕ∞) + ((publicKey F p.2).length + (Qc + (1 + (1 + (1 +
        (p.2.secParam + (Ch + (1 + (1 + 1))))))))) := by
        refine add_le_add hsec.le (add_le_add le_rfl (add_le_add hc (iSup₂_le fun c hc' =>
          add_le_add le_rfl (add_le_add hcoin (iSup₂_le fun b _ => add_le_add le_rfl
            (add_le_add hsec.le (add_le_add (Nat.cast_le.2 (hch c hc' b))
              (add_le_add (hguess _) (iSup₂_le fun g _ => ?_)))))))))
        simp [price, encData, enc]
    _ = _ := by push_cast; ring

end CostDReduction

variable (F : PrimeOrderGroupFamily)

open CostDReduction in
/-- The one-time DDH reduction is strict PPT, by the realization theorem of D applied to `term`. -/
theorem ddhReduction_isPPT_of_costD {adv : Encryption.WordAdversary} (hA : adv.IsPPT) :
    (ddhReduction F adv).IsPPT := by
  -- Polynomial bounds on the adversary's selections and on the challenge.
  obtain ⟨cc, dc, hcc⟩ := hA.choose.on.length_le
  obtain ⟨ch, dh, hch⟩ := (prim_polyTime F Prim.challenge).polyBounded_length.exists_le
  let Qc (p : ℕ × F.DDHInput) : ℕ :=
    cc * ((encPair encUnary encBits (p.2.secParam, publicKey F p.2)).length + 1) ^ dc
  have hS : ComputableInPolyTime (fun p : ℕ × F.DDHInput => p.2.secParam)
      (encPair encUnary F.encDDHInput) encUnary := by fun_prop
  have hK : ComputableInPolyTime (fun p : ℕ × F.DDHInput => publicKey F p.2)
      (encPair encUnary F.encDDHInput) encBits := by unfold publicKey; fun_prop
  have hpk : ComputableInPolyTime (fun p : ℕ × F.DDHInput => (p.2.secParam, publicKey F p.2))
      (encPair encUnary F.encDDHInput) (encPair encUnary encBits) := hS.prod hK
  have hQc := (PolyBounded.const cc).mul ((hpk.polyBounded_length.add (.const 1)).pow dc)
  have hX : PolyBounded (fun p => (encPair encUnary F.encDDHInput p).length)
      fun p : ℕ × F.DDHInput => (F.encDDHInput p.2).length :=
    PolyBounded.self.mono fun p => length_le_encPair_right _ _ p
  let bound (p : ℕ × F.DDHInput) : ℕ := 2 * p.2.secParam + (publicKey F p.2).length + Qc p +
    ch * (2 * (F.encDDHInput p.2).length + 2 * Qc p + 4) ^ dh + 6
  have hpoly : PolyBounded (fun p => (encPair encUnary F.encDDHInput p).length) bound :=
    ((((((PolyBounded.const 2).mul hS.polyBounded_length).add hK.polyBounded_length).add hQc).add
      ((PolyBounded.const ch).mul (((((PolyBounded.const 2).mul hX).add
        ((PolyBounded.const 2).mul hQc)).add (.const 4)).pow dh))).add (.const 6)).mono
      fun p => by simp [bound, Qc]
  have h := isPPTOn_den_of_costUnder_le (B := ground F) (E := effect F) (enc F)
    StepClass.isNatRep_encUnary (handler F adv) (term F) (term_firstOrder F)
    (fun e _ => handler_isPPTOn F hA e) (fun p _ => prim_polyTime F p) (price F) (charge F adv)
    (.inl le_rfl) (fun _ _ => ⟨0, fun _ => le_self_add⟩)
    (fun e _ => ⟨0, fun x y hy => by simpa using length_le_charge F ⟨e, x⟩ y hy⟩) hpoly
    fun p => costUnder_eval_le F p (iSup₂_le fun y hy => Nat.cast_le.2 (hcc _ y hy))
      fun c hc b => (hch (p.2, c, b)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        have := hcc (p.2.secParam, publicKey F p.2) c hc
        simp only [Qc, encData, enc, length_encPair, encBool_apply, List.length_singleton] at this ⊢
        omega) _))
  -- Drop the counter, then read the denotation of `term` as the reduction.
  refine (h.preprocess (prepare := fun x => ((0 : ℕ), x)) (by fun_prop)).congr fun x =>
    congrArg Cslib.ProbComp.eval ?_
  rw [ddhReduction_eq]
  simp only [term, Tm.den_letE, Tm.den_query, Tm.den_pair, Tm.den_prim, Tm.den_var, Tm.den_snd,
    Tm.den_unit, bind_assoc, pure_bind, FreeM.liftM_bind, FreeM.liftM_pure, FreeM.liftM_lift',
    Val.toData, Val.ofData, counterEnv, ScopedSignature.Env.cons, Prim.apply, handler, publicKey,
    challenge, oneTimeChoice, id_eq, Prod.mk.eta]

end VCVioFrontier.ElGamal
