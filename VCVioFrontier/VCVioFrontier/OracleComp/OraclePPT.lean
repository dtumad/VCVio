/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.PFunctor.Handler.Stateful.OraclePPT
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Relabel
public import VCVioFrontier.OracleComp.RandomOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Strict oracle PPT for typed adversaries and reductions

A reduction runs an adversary `OracleComp (unifSpec + (P →ₒ R)) B`, answers its typed calls, and
uses its result. This file states that such programs are strict PPT through PolyFunFrontier's
`PFunctor.IsOraclePPTAlong`, which writes the calls on words by a codec, and gives the rules that
certify a reduction as written, with `simulateQ`, `OracleComp.mapLens` and
`OracleComp.runWithLoggedOracle`. The types `P`, `R` and `B` and the key on which a reduction
depends are functions of one encoded input, so one certificate covers every security parameter.

## Main definitions

* `VCVioFrontier.oracleLens`, `oracleLens₂`: the interface of uniform draws and one or two typed
  oracles, written on words by bounded codecs.
* `VCVioFrontier.drawImpl`, `drawImplFree`: the simulation that answers the typed calls by a given
  program, with or without state, and forwards the draws.

## Main statements

* `VCVioFrontier.isOraclePPTAlong_run_simulateQ`, `isOraclePPTAlong_simulateQ`: a strict PPT
  adversary simulated by a strict PPT program is strict PPT.
* `VCVioFrontier.isOraclePPTAlong_simulateQ_add`: the case of two oracles, each certified on its
  own.
* `VCVioFrontier.isOraclePPTAlong_liftM`, `isOraclePPTAlong_query`: draws and typed calls.
* `VCVioFrontier.isOraclePPTAlong_mapLens_translateLens`: sending each call `p` as the call `f p`.
* `VCVioFrontier.isOraclePPTAlong_runWithLoggedOracle`: an adversary run against a strict PPT
  algorithm that logs its calls is strict PPT, with the log in its result.
* `VCVioFrontier.isOraclePPTAlong_collisionCandidate_runWithLoggedOracle`: searching that log for a
  message that collides with the output of the adversary.
-/

public section

open PFunctor OracleSpec OracleComp Turing.MultiTapeTM Cslib.Probability

namespace VCVioFrontier

/-! ## Typed oracles written on words -/

section Interface

variable {Op ι P R S : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}

/-- The interface of uniform draws and one typed oracle, written on words by a codec. -/
@[expose] def oracleLens (c : BoundedCodec Op P fun _ => R) :
    WordLens Op (unifSpec + (P →ₒ R)).toPFunctor where
  toLens := c.wordLens.toLens ∘ₗ probOracleLens P R
  draw n := (unifSpec + (P →ₒ R)).query (.inl n)
  mapLens_draw _ := rfl

/-- The simulation that answers a typed call by `H` and forwards a draw to the imported
interface. -/
@[expose] def drawImpl (W : WordLens Op spec.toPFunctor) (H : P → StateT S (OracleComp spec) R) :
    QueryImpl (unifSpec + (P →ₒ R)) (StateT S (OracleComp spec)) where
  toFun
    | .inl n => StateT.lift (W.draw n)
    | .inr p => H p

/-- `drawImpl` without a state. -/
@[expose] def drawImplFree (W : WordLens Op spec.toPFunctor) (H : P → OracleComp spec R) :
    QueryImpl (unifSpec + (P →ₒ R)) (OracleComp spec) where
  toFun
    | .inl n => W.draw n
    | .inr p => H p

/-- The interface of uniform draws and two typed oracles, as PolyFun's interface of draws and calls
of one of two kinds. -/
@[expose] def probOracleLens₂ (P R P' R' : Type) :
    Lens (unifSpec + (P →ₒ R) + (P' →ₒ R')).toPFunctor
      (probOracle (Cslib.OracleSpec.sum (fun _ : P => R) fun _ : P' => R')) :=
  (fun
    | .inl (.inl n) => .inl n
    | .inl (.inr p) => .inr (.inl p)
    | .inr p => .inr (.inr p)) ⇆ fun
    | .inl (.inl _) => id
    | .inl (.inr _) => id
    | .inr _ => id

/-- The interface of uniform draws and two typed oracles, written on words by a codec for each. -/
@[expose] def oracleLens₂ {Op' P' R' : Type} (c : BoundedCodec Op P fun _ => R)
    (c' : BoundedCodec Op' P' fun _ => R') :
    WordLens (Op ⊕ Op') (unifSpec + (P →ₒ R) + (P' →ₒ R')).toPFunctor where
  toLens := (c.sum c').wordLens.toLens ∘ₗ probOracleLens₂ P R P' R'
  draw n := (unifSpec + (P →ₒ R) + (P' →ₒ R')).query (.inl (.inl n))
  mapLens_draw _ := rfl

/-- A closed program with its draws made through `oracleLens c` is the program lifted to the
interface. -/
theorem sample_oracleLens (c : BoundedCodec Op P fun _ => R) (p : ProbComp α) :
    (oracleLens c).sample p = (liftM p : OracleComp (unifSpec + (P →ₒ R)) α) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp; rfl
  | query_bind n k ih =>
    simp only [liftM_bind, ← ih]
    rfl

/-- Simulation by `drawImpl` is PolyFun's run of the relabelled program against the package that
forwards draws. -/
theorem simulateQ_drawImpl (W : WordLens Op spec.toPFunctor)
    (H : P → StateT S (OracleComp spec) R) (oa : OracleComp (unifSpec + (P →ₒ R)) α) (s : S) :
    (simulateQ (drawImpl W H) oa).run s =
      (W.forwardDraws H).run (FreeM.mapLens (probOracleLens P R) oa) s := by
  unfold Handler.Stateful.run simulateQ
  rw [FreeM.liftM_mapLens]
  congr 2
  funext t
  rcases t with n | p <;> exact (id_map _).symm

/-- Simulation by `drawImplFree` is the fold of the relabelled program by the handler that forwards
draws. -/
theorem simulateQ_drawImplFree (W : WordLens Op spec.toPFunctor) (H : P → OracleComp spec R)
    (oa : OracleComp (unifSpec + (P →ₒ R)) α) :
    simulateQ (drawImplFree W H) oa =
      (FreeM.mapLens (probOracleLens P R) oa).liftM (W.forwardDrawsFree H) := by
  unfold simulateQ
  rw [FreeM.liftM_mapLens]
  congr 1
  funext t
  rcases t with n | p <;> exact (id_map _).symm

/-- Simulation of two typed oracles is the fold of the relabelled program by the handler that
answers each kind of call by its own program and forwards draws. -/
theorem simulateQ_drawImplFree_add {P' R' : Type} (W : WordLens Op spec.toPFunctor)
    (H : P → OracleComp spec R) (H' : QueryImpl (P' →ₒ R') (OracleComp spec))
    (oa : OracleComp (unifSpec + (P →ₒ R) + (P' →ₒ R')) α) :
    simulateQ (drawImplFree W H + H') oa =
      (FreeM.mapLens (probOracleLens₂ P R P' R') oa).liftM
        (W.forwardDrawsFree (spec := Cslib.OracleSpec.sum (fun _ : P => R) fun _ : P' => R') fun
          | .inl p => H p
          | .inr p => H' p) := by
  unfold simulateQ
  rw [FreeM.liftM_mapLens]
  congr 1
  funext t
  rcases t with (n | p) | p <;> exact (id_map _).symm

end Interface

variable {X Op Ext : Type} [DecidableEq Op] [DecidableEq Ext] {ι : X → Type}
  {spec : ∀ x, OracleSpec.{0, 0} (ι x)} {P Q R S α : X → Type} {input : X ↪ List Bool}
  {operation : Op ↪ List Bool} {operation' : Ext ↪ List Bool} {encP : ∀ x, P x ↪ List Bool}
  {encQ : ∀ x, Q x ↪ List Bool} {encS : ∀ x, S x ↪ List Bool} {encA : ∀ x, α x ↪ List Bool}
  {c : ∀ x, BoundedCodec Op (P x) fun _ => R x} {W : ∀ x, WordLens Ext (spec x).toPFunctor}

/-- A typed program is certified exactly when its relabelling in PolyFun's interface of draws and
typed calls is. -/
theorem isOraclePPTAlong_oracleLens_iff {oa : ∀ x, OracleComp (unifSpec + (P x →ₒ R x)) (α x)} :
    IsOraclePPTAlong (fun x => oracleLens (c x)) input encA oa ↔
      IsOraclePPTAlong (fun x => (c x).wordLens) input encA
        fun x => FreeM.mapLens (probOracleLens (P x) (R x)) (oa x) :=
  ⟨fun h => h.of_mapLens_eq fun _ => (FreeM.mapLens_mapLens ..).symm,
    fun h => h.of_mapLens_eq fun _ => FreeM.mapLens_mapLens ..⟩

/-- A program with two typed oracles is certified exactly when its relabelling in PolyFun's
interface of draws and calls of one of two kinds is. -/
theorem isOraclePPTAlong_oracleLens₂_iff {Op' : Type} [DecidableEq Op'] {P' R' : X → Type}
    {c' : ∀ x, BoundedCodec Op' (P' x) fun _ => R' x}
    {oa : ∀ x, OracleComp (unifSpec + (P x →ₒ R x) + (P' x →ₒ R' x)) (α x)} :
    IsOraclePPTAlong (fun x => oracleLens₂ (c x) (c' x)) input encA oa ↔
      IsOraclePPTAlong (fun x => ((c x).sum (c' x)).wordLens) input encA
        fun x => FreeM.mapLens (probOracleLens₂ (P x) (R x) (P' x) (R' x)) (oa x) :=
  ⟨fun h => h.of_mapLens_eq fun _ => (FreeM.mapLens_mapLens ..).symm,
    fun h => h.of_mapLens_eq fun _ => FreeM.mapLens_mapLens ..⟩

/-! ## Simulation -/

/-- **Simulation by a package.** A strict PPT adversary, simulated from a polynomial-time initial
state by a strict PPT program for each call, is strict PPT over the interface of those programs,
with the final state in its result. Each call may lengthen the encoded state by a polynomial in the
input and the call. -/
theorem isOraclePPTAlong_run_simulateQ (hc : BoundedCodec.IsUniform input operation c encP)
    {oa : ∀ x, OracleComp (unifSpec + (P x →ₒ R x)) (α x)}
    {H : ∀ x, P x → StateT (S x) (OracleComp (spec x)) (R x)} {init : ∀ x, S x}
    (hoa : IsOraclePPTAlong (fun x => oracleLens (c x)) input encA oa)
    (hH : IsOraclePPTAlong (X := Σ y : Σ x, P x, S y.1) (fun z => W z.1.1)
      (encSigma (encSigma input encP) fun y => encS y.1)
      (fun z => encProd ((c z.1.1).encodeReply z.1.2) (encS z.1.1))
      fun z => (H z.1.1 z.1.2).run z.2)
    (hinit : DComputableInPolyTime init input encS) {growth : (Σ x, P x) → ℕ}
    (hgrowth : PolyBounded (fun y => (encSigma input encP y).length) growth)
    (hstep : ∀ x p s r, r ∈ support ((H x p).run s) →
      (encS x r.2).length ≤ (encS x s).length + growth ⟨x, p⟩) :
    IsOraclePPTAlong W input (fun x => encProd (encA x) (encS x)) fun x =>
      (simulateQ (drawImpl (W x) (H x)) (oa x)).run (init x) :=
  ((isOraclePPTAlong_oracleLens_iff.mp hoa).run_stateful hc hH hinit hgrowth hstep).of_eq
    fun x => (simulateQ_drawImpl (W x) (H x) (oa x) (init x)).symm

/-- **Simulation without state.** A strict PPT adversary whose calls are answered by a strict PPT
program is strict PPT over the interface of that program. -/
theorem isOraclePPTAlong_simulateQ (hc : BoundedCodec.IsUniform input operation c encP)
    {oa : ∀ x, OracleComp (unifSpec + (P x →ₒ R x)) (α x)}
    {H : ∀ x, P x → OracleComp (spec x) (R x)}
    (hoa : IsOraclePPTAlong (fun x => oracleLens (c x)) input encA oa)
    (hH : IsOraclePPTAlong (X := Σ x, P x) (fun y => W y.1) (encSigma input encP)
      (fun y => (c y.1).encodeReply y.2) fun y => H y.1 y.2) :
    IsOraclePPTAlong W input encA fun x => simulateQ (drawImplFree (W x) (H x)) (oa x) :=
  ((isOraclePPTAlong_oracleLens_iff.mp hoa).liftM_forwardDraws hc hH).of_eq
    fun x => (simulateQ_drawImplFree (W x) (H x) (oa x)).symm

/-- **Simulation of two oracles.** A strict PPT adversary with two typed oracles, each answered by a
strict PPT program, is strict PPT over the interface of those programs. Each oracle is certified on
its own. -/
theorem isOraclePPTAlong_simulateQ_add {Op' : Type} [DecidableEq Op'] {P' R' : X → Type}
    {operation₂ : Op' ↪ List Bool} {encP' : ∀ x, P' x ↪ List Bool}
    {c' : ∀ x, BoundedCodec Op' (P' x) fun _ => R' x}
    (hc : BoundedCodec.IsUniform input operation c encP)
    (hc' : BoundedCodec.IsUniform input operation₂ c' encP')
    {oa : ∀ x, OracleComp (unifSpec + (P x →ₒ R x) + (P' x →ₒ R' x)) (α x)}
    {H : ∀ x, P x → OracleComp (spec x) (R x)}
    {H' : ∀ x, QueryImpl (P' x →ₒ R' x) (OracleComp (spec x))}
    (hoa : IsOraclePPTAlong (fun x => oracleLens₂ (c x) (c' x)) input encA oa)
    (hH : IsOraclePPTAlong (X := Σ x, P x) (fun y => W y.1) (encSigma input encP)
      (fun y => (c y.1).encodeReply y.2) fun y => H y.1 y.2)
    (hH' : IsOraclePPTAlong (X := Σ x, P' x) (fun y => W y.1) (encSigma input encP')
      (fun y => (c' y.1).encodeReply y.2) fun y => H' y.1 y.2) :
    IsOraclePPTAlong W input encA fun x => simulateQ (drawImplFree (W x) (H x) + H' x) (oa x) :=
  ((isOraclePPTAlong_oracleLens₂_iff.mp hoa).liftM_forwardDraws (hc.sum hc') (.sum hH hH')).of_eq
    fun x => (simulateQ_drawImplFree_add (W x) (H x) (H' x) (oa x)).symm

/-! ## Draws, calls and relabelled calls -/

/-- A strict PPT closed program, lifted to an interface with a typed oracle. -/
theorem isOraclePPTAlong_liftM [Finite Op] {p : ∀ x, ProbComp (α x)}
    (hp : IsPPTOn input encBits fun x => encA x <$> p x) :
    IsOraclePPTAlong (fun x => oracleLens (c x)) input encA fun x =>
      (liftM (p x) : OracleComp (unifSpec + (P x →ₒ R x)) (α x)) :=
  (IsOraclePPTAlong.sample hp).of_eq fun x => sample_oracleLens (c x) (p x)

/-- One typed call, at a value computed from the input in polynomial time. -/
theorem isOraclePPTAlong_query [Finite Op] (hc : BoundedCodec.IsUniform input operation c encP)
    {p : ∀ x, P x} (hp : DComputableInPolyTime p input encP) :
    IsOraclePPTAlong (fun x => oracleLens (c x)) input (fun x => (c x).encodeReply (p x)) fun x =>
      (liftM ((unifSpec + (P x →ₒ R x)).query (.inr (p x))) :
        OracleComp (unifSpec + (P x →ₒ R x)) (R x)) :=
  isOraclePPTAlong_oracleLens_iff.mpr (IsOraclePPTAlong.call hc hp)

/-- Sending each call `p` of a strict PPT adversary as the call `f x p`, for a polynomial-time
`f`, when the two codecs write replies alike. -/
theorem isOraclePPTAlong_mapLens_translateLens [Finite Ext]
    {d : ∀ x, BoundedCodec Ext (Q x) fun _ => R x}
    (hc : BoundedCodec.IsUniform input operation c encP)
    (hd : BoundedCodec.IsUniform input operation' d encQ) {f : ∀ x, P x → Q x}
    (hreply : ∀ x p, (d x).encodeReply (f x p) = (c x).encodeReply p)
    {oa : ∀ x, OracleComp (unifSpec + (P x →ₒ R x)) (α x)}
    (hoa : IsOraclePPTAlong (fun x => oracleLens (c x)) input encA oa)
    (hf : DComputableInPolyTime (fun y : Σ x, P x => f y.1 y.2) (encSigma input encP)
      fun y => encQ y.1) :
    IsOraclePPTAlong (fun x => oracleLens (d x)) input encA fun x =>
      (oa x).mapLens (translateLens unifSpec (f x)) := by
  have hcall := isOraclePPTAlong_query (hd.comp (.sigmaFst input encP)) hf
  simp only [hreply] at hcall
  refine (isOraclePPTAlong_simulateQ hc hoa (W := fun x => oracleLens (d x)) (H := fun x p =>
    liftM ((unifSpec + (Q x →ₒ R x)).query (.inr (f x p)))) hcall).of_eq fun x => ?_
  rw [mapLens_eq_simulateQ]
  congr 1
  ext t : 1
  rcases t with n | p <;> exact (id_map _).symm

/-! ## Logged oracles -/

/-- The simulation that logs calls in a state prepends its initial log to the log of
`OracleComp.runWithLoggedOracle`. -/
theorem run_simulateQ_drawImpl_logCalls {P R α : Type} (tag : P → ProbComp R)
    (oa : OracleComp (unifSpec + (P →ₒ R)) α) (log : QueryLog (P →ₒ R)) :
    (simulateQ (drawImpl (spec := unifSpec) WordLens.coins (logCalls tag)) oa).run log =
      (fun z => (z.1, log ++ z.2)) <$>
        runWithLoggedOracle (QueryImpl.mk tag : QueryImpl (P →ₒ R) ProbComp) oa := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure a => simp [runWithLoggedOracle_def]
  | query_bind t k ih =>
    simp only [runWithLoggedOracle_def] at ih ⊢
    have hstep : ((drawImpl (spec := unifSpec) WordLens.coins (logCalls tag)) t).run log =
        (fun a => (a.1, log ++ a.2)) <$> ((unifSpec.passthrough +
          (QueryImpl.mk tag : QueryImpl (P →ₒ R) ProbComp).withLogging) t).run := by
      rcases t with n | p
      · exact (show _ = (fun u => (u, log)) <$> (unifSpec.query n : ProbComp _) from rfl).trans
          (by simp)
      · exact (show _ = (fun r => (r, log ++ [⟨p, r⟩])) <$> tag p from rfl).trans (by simp)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind', map_bind,
      ih, hstep, bind_map_left, Functor.map_map, Prod.map_fst, Prod.map_snd, id_eq,
      List.append_assoc]

/-- **Logged oracles.** A strict PPT adversary run against a strict PPT algorithm that logs its
calls is strict PPT, with the log in its result. -/
theorem isOraclePPTAlong_runWithLoggedOracle (hc : BoundedCodec.IsUniform input operation c encP)
    {oa : ∀ x, OracleComp (unifSpec + (P x →ₒ R x)) (α x)} {tag : ∀ x, P x → ProbComp (R x)}
    (hoa : IsOraclePPTAlong (fun x => oracleLens (c x)) input encA oa)
    (htag : IsPPTOn (encSigma input encP) encBits fun y =>
      (c y.1).encodeReply y.2 <$> tag y.1 y.2) :
    IsOraclePPTAlong (fun _ => WordLens.coins) input
      (fun x => encProd (encA x) (encList (encSigma (encP x) (c x).encodeReply))) fun x =>
        runWithLoggedOracle (QueryImpl.mk (tag x) : QueryImpl (P x →ₒ R x) ProbComp) (oa x) :=
  ((isOraclePPTAlong_oracleLens_iff.mp hoa).run_logCalls hc
    (isOraclePPTAlong_coins_iff.mpr htag)).of_eq fun x =>
      (simulateQ_drawImpl _ _ _ _).symm.trans
        ((run_simulateQ_drawImpl_logCalls (tag x) (oa x) []).trans (id_map _))

/-! ## Searching a log -/

/-- The candidate collision of a message in a log (`QueryLog.collisionCandidate`) is found in
polynomial time when the hash is. -/
theorem dcomputableInPolyTime_collisionCandidate {D : X → Type} [∀ x, DecidableEq (P x)]
    [∀ x, DecidableEq (D x)] {encR : ∀ x, P x → (R x ↪ List Bool)} {encD : ∀ x, D x ↪ List Bool}
    {f : ∀ x, P x → D x} {msg : ∀ x, P x} {log : ∀ x, QueryLog (P x →ₒ R x)}
    (hf : DComputableInPolyTime (fun y : Σ x, P x => f y.1 y.2) (encSigma input encP)
      fun y => encD y.1)
    (hmsg : DComputableInPolyTime msg input encP)
    (hlog : DComputableInPolyTime log input fun x => encList (encSigma (encP x) (encR x))) :
    DComputableInPolyTime (fun x => QueryLog.collisionCandidate (f x) (msg x) (log x)) input
      fun x => encProd (encP x) (encP x) := by
  let encEntry := fun x => encSigma (encP x) (encR x)
  have hfst := ComputableInPolyTime.sigmaFst input encEntry
  have hq := (DComputableInPolyTime.snd (input := input) (encB := encEntry)).pairFst
  have hm := hmsg.comp hfst
  have hfq := hf.comp (DComputableInPolyTime.sigmaMk hfst hq)
  have hfm := hf.comp (DComputableInPolyTime.sigmaMk
    (b := fun e : Σ x, Σ _ : P x, R x => msg e.1) hfst hm)
  have hfind := hlog.find (encB := encEntry)
    (t := fun x e => decide (e.1 ≠ msg x ∧ f x e.1 = f x (msg x)))
    ((hq.decide_eq hm).decide_not.decide_and (hfq.decide_eq hfm))
  refine (hmsg.prod (DComputableInPolyTime.optionElim (s := fun _ e => e.1) hfind hmsg
    hq)).of_enc_eq fun x => ?_
  unfold QueryLog.collisionCandidate
  cases (log x).find? fun e => decide (e.1 ≠ msg x ∧ f x e.1 = f x (msg x)) <;> rfl

/-- Run an adversary that outputs a message with a reply against an algorithm that logs its calls,
and pair the message with the first logged message that collides with it under `f`. -/
theorem isOraclePPTAlong_collisionCandidate_runWithLoggedOracle {D : X → Type}
    [∀ x, DecidableEq (P x)] [∀ x, DecidableEq (D x)] {encR : ∀ x, R x ↪ List Bool}
    {encD : ∀ x, D x ↪ List Bool} (hc : BoundedCodec.IsUniform input operation c encP)
    {oa : ∀ x, OracleComp (unifSpec + (P x →ₒ R x)) (P x × R x)} {tag : ∀ x, P x → ProbComp (R x)}
    {f : ∀ x, P x → D x}
    (hoa : IsOraclePPTAlong (fun x => oracleLens (c x)) input (fun x => encProd (encP x) (encR x))
      oa)
    (htag : IsPPTOn (encSigma input encP) encBits fun y =>
      (c y.1).encodeReply y.2 <$> tag y.1 y.2)
    (hf : DComputableInPolyTime (fun y : Σ x, P x => f y.1 y.2) (encSigma input encP)
      fun y => encD y.1) :
    IsOraclePPTAlong (fun _ => WordLens.coins) input (fun x => encProd (encP x) (encP x)) fun x =>
      (fun z => QueryLog.collisionCandidate (f x) z.1.1 z.2) <$>
        runWithLoggedOracle (QueryImpl.mk (tag x) : QueryImpl (P x →ₒ R x) ProbComp) (oa x) := by
  let encRun := fun x => encProd (encProd (encP x) (encR x))
    (encList (encSigma (encP x) (c x).encodeReply))
  have hrun := DComputableInPolyTime.snd (input := input) (encB := encRun)
  have hfst := ComputableInPolyTime.sigmaFst input encRun
  have hf' : DComputableInPolyTime (fun y : Σ z : Σ x, (P x × R x) × QueryLog (P x →ₒ R x), P z.1 =>
      f y.1.1 y.2) (encSigma (encSigma input encRun) fun z => encP z.1) fun y => encD y.1.1 :=
    hf.comp (DComputableInPolyTime.sigmaMk (hfst.comp (.sigmaFst _ _)) .snd)
  exact (isOraclePPTAlong_runWithLoggedOracle hc hoa htag).map
    (dcomputableInPolyTime_collisionCandidate (encD := fun z => encD z.1)
      (f := fun z : Σ x, (P x × R x) × QueryLog (P x →ₒ R x) => f z.1) hf' hrun.fst'.fst' hrun.snd')

end VCVioFrontier
