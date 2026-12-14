/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Interop.Squirrel.ChainCost
public import Interop.Squirrel.Pullback

/-!
# A finite bound for the ratchet before corruption

An update pulls an attacker back by guessing a query and projecting the previous key.
Its error is the sum of the PRF.R candidate bounds. A public oracle query leaves the
key unchanged. The initial bound is the largest allowed point mass of the secret.
The parameters can vary by update. `Fits` checks them against each translated machine,
including the space for the guessed index on the attacker tape.
-/

public section

namespace Interop.Squirrel.Chain

open IPFunctor IPFunctor.ScopedSignature OracleComp OracleSpec

variable {M : Model decl}

/-- A machine attempting to recover the chain key with access to the keyed oracle. -/
abbrev Attack (M : Model decl) := AdvMachine M ([] ++ [Ty.arrow msg msg]) msg

/-- Read and query budgets at each update, indexed by the history preceding it. -/
structure Schedule where
  /-- Tape prefix available to the machine and the update message. -/
  reads : List Step → Polynomial ℕ
  /-- Bound on queries by the current machine. -/
  queries : List Step → Polynomial ℕ

namespace Schedule

variable (s : Schedule) (C : AdvClass M) (env : Env (Kind.Value M) []) (η : ℕ)

/-- The predecessor machine guesses the input to the keyed hash and returns its first field. -/
@[expose] def previous (h : List Step) (g : Attack M) : Attack M :=
  AdvMachine.ofApp (AdvMachine.ofFn (Fn.fst : decl.Fn _) (by decide))
    (g.rwGuess (τs := []) (a := msg) (b := msg) (β := msg)
      (s.reads h) (s.queries h) trivial trivial)

/-- The guessing and projection steps preserve admission when message coins have
polynomial length. -/
theorem previous_mem (hc : M.PolyCoins msg) (h : List Step) {g : Attack M} (hg : C.mem g) :
    C.mem (s.previous h g) :=
  C.ofApp_mem (C.ofFn_mem _ _) (C.rwGuess_mem _ _ _ _ hc hg)

/-- A successful guess of the update message recovers the previous key on the same tape. -/
theorem guess_le_previous (hf : FstPair M) (h : List Step) (g : Attack M) :
    deduceAdv (g.rwGuess (τs := []) (a := msg) (b := msg) (β := msg)
        (s.reads h) (s.queries h) trivial trivial).eval
        (Vec.rv M C leak env) ((P.close (msgA h)).denote (fullInterp M C) env) η ≤
      deduceAdv (s.previous h g).eval (Vec.rv M C leak env)
        ((P.close (ck h)).denote (fullInterp M C) env) η := by
  unfold deduceAdv
  refine prEvent_mono _ _ _ fun ρ hρ => ?_
  erw [previous, AdvMachine.appVals_eval_ofApp, AdvMachine.appVals_eval_ofFn, hρ,
    msgA, close_pairO, denote_pairT]
  exact hf _ _ _

/-- For every update the current machine and the message stay inside the tape prefix.
The index bits must fit after that prefix at the chosen parameter. -/
@[expose] def Fits : List Step → Attack M → Prop
  | [], _ => True
  | .ROM :: h, g => Fits h g
  | .A :: h, g =>
    Machine.ReadsBelow g (fun n => (s.reads h).eval n) ∧
    Machine.QueryBound g (fun n => (s.queries h).eval n) ∧
    ((P.close (msgA h)).denote (fullInterp M C) env).ReadsBelow (fun n => (s.reads h).eval n) ∧
    (s.reads h).eval η + Nat.clog 2 ((s.queries h).eval η) ≤ M.lenA η ∧
    Fits h (s.previous h g)

/-- One update charges one PRF advantage and one point mass per candidate message.
The guessing factor multiplies only the predecessor's score. -/
@[expose] noncomputable def update (hU : M.UniformSampler msg) (ε : ENNReal) (h : List Step) :
    PFunctor.WeightedPullback ENNReal (Attack M) (Attack M) where
  weights g := Finsupp.single (s.previous h g) (2 ^ Nat.clog 2 ((s.queries h).eval η))
  residual g := ((msgA h :: P.calls (msgA h)).map fun t =>
    P.prfAdv M η hU (P.rightReduction η trivial trivial Env.empty t g) + ε).sum

/-- Substitute predecessor bounds back to the initial point mass. -/
@[expose] noncomputable def budget (hU : M.UniformSampler msg) (ε : ENNReal) :
    List Step → Attack M → ENNReal
  | [], _ => ε
  | .ROM :: h, g => budget hU ε h g
  | .A :: h, g => (s.update η hU ε h).bound (budget hU ε h) g

/-- Concrete counterpart of `secrecyBase` for any fixed history without corruption. -/
theorem secrecy_le (hU : M.UniformSampler msg) (hf : FstPair M) {ε : ENNReal}
    (hε : ∀ y, Pr{let r ← $ᵗ (M.Coin η msg)}[M.sample η msg r = y] ≤ ε)
    (h : List Step) (g : Attack M) (hfit : s.Fits C env η h g) :
    deduceAdv g.eval (Vec.rv M C leak env)
        ((P.close (ck h)).denote (fullInterp M C) env) η ≤ s.budget η hU ε h g := by
  induction h generalizing g with
  | nil =>
    rw [ck, close_sO, budget]
    exact deduceAdv_nameAt_le (Name.s : decl.Name _ _) (Fn.idx : decl.Fn _) g.eval
      (leak_avoids.freshAt (fun _ => rfl) C env) η hε
  | cons step h ih =>
    cases step with
    | ROM =>
      rw [Fits] at hfit
      rw [ck, budget]
      exact ih g hfit
    | A =>
      rw [Fits] at hfit
      obtain ⟨hr, hq, hm, ht, hprev⟩ := hfit
      obtain ⟨hg, _, hku, hkm, hpu, hpm, hfu, hfm⟩ := instR_syntactic h
      have hstep := P.rightAdvantage_le trivial trivial (Env.empty : OVec P [] []) g hU
        (msgA h) hg hku hkm hpu hpm hfu hfm C env hr hq (fun _ x => nomatch x) hm ht hε
      have hz : Pr{let ρ ← $ᵗ (M.Tape η)}[
          (P.psiMsgVec (Env.empty : OVec P [] []) (msgA h)).denote
            (fullInterp M C) env η ρ = false] = 0 := by
        refine prEvent_eq_zero_of_forall_not _ _ fun ρ hρ => ?_
        rw [Bool.eq_false_iff] at hρ
        exact hρ ((P.psiMsgVec_eq_true_iff C _ _ env ρ).2
          fun _ ht' => absurd ht' List.not_mem_nil)
      rw [hz, zero_add, add_comm] at hstep
      rw [ck, PRFSymbols.close_call, budget, PFunctor.WeightedPullback.bound, update]
      simp only [Finsupp.linearCombination_single, smul_eq_mul]
      exact hstep.trans (add_le_add_right (mul_le_mul_of_nonneg_left
        ((s.guess_le_previous C env η hf h g).trans (ih _ hprev)) zero_le) _)

end Schedule

/-! ## From the public frame to oracle access -/

variable (att : AdvMachine M [frm] msg)

/-- Append a computed output to a computed frame. -/
@[expose] def appendOutput {ts : List (Ty Base)} (f : AdvMachine M ts frm)
    (x : AdvMachine M ts msg) : AdvMachine M ts frm :=
  AdvMachine.ofApp (AdvMachine.ofApp (AdvMachine.ofFn (Fn.pairF : decl.Fn _) (by decide)) f) x

theorem appVals_appendOutput {ts : List (Ty Base)} (f : AdvMachine M ts frm)
    (x : AdvMachine M ts msg) {η : ℕ} (r : M.TapeA η) (e : Vals M η ts) :
    Ty.appVals ((appendOutput f x).eval η r) e =
      M.fn η (Fn.pairF : decl.Fn _) (Ty.appVals (f.eval η r) e) (Ty.appVals (x.eval η r) e) := by
  rw [appendOutput, AdvMachine.appVals_eval_ofApp, AdvMachine.appVals_eval_ofApp]
  erw [AdvMachine.appVals_eval_ofFn]

/-- Reconstruct a public frame from the keyed oracle and a machine implementing the
attacker's input function. Its input vector has a single entry, the oracle. -/
@[expose] def frameSim : List Step → AdvMachine M [Ty.arrow msg msg] frm
  | [] => AdvMachine.ofFn (Fn.emptyF : decl.Fn _) (by decide)
  | .A :: h => appendOutput (frameSim h)
      (AdvMachine.ofFn (Fn.empty : decl.Fn _) (by decide))
  | .ROM :: h => appendOutput (frameSim h)
      (AdvMachine.ofApp (AdvMachine.ofInput .zero (by decide)) (att.comp (frameSim h)))

/-- Admissibility of the input machine suffices for every fixed public history. -/
theorem frameSim_mem (C : AdvClass M) (ha : C.mem att) (h : List Step) :
    C.mem (frameSim att h) := by
  induction h with
  | nil =>
    rw [frameSim]
    exact C.ofFn_mem _ _
  | cons step h ih =>
    cases step with
    | A =>
      rw [frameSim, appendOutput]
      exact C.ofApp_mem (C.ofApp_mem (C.ofFn_mem _ _) ih) (C.ofFn_mem _ _)
    | ROM =>
      rw [frameSim, appendOutput]
      exact C.ofApp_mem (C.ofApp_mem (C.ofFn_mem _ _) ih)
        (C.ofApp_mem (C.ofInput_mem _ _) (C.comp_mem ha ih))

/-- The simulator and the source frame agree on each tape, provided `att` realizes the
declared input function on the attacker tape. -/
theorem frameSim_eq (C : AdvClass M) (env : Env (Kind.Value M) [])
    (η : ℕ) (hatt : ∀ r, att.eval η r = M.att η (Att.att : decl.Att) r)
    (h : List Step) (ρ : M.Tape η) :
    Ty.appVals ((frameSim att h).eval η ρ.1) (Vec.rv M C leak env η ρ) =
      (P.close (frame h)).denote (fullInterp M C) env η ρ := by
  induction h with
  | nil =>
    erw [frameSim, AdvMachine.appVals_eval_ofFn, frame, close_emptyF]
    rfl
  | cons step h ih =>
    cases step with
    | A =>
      rw [frameSim, appVals_appendOutput, ih, frame, close_pairFO, close_emptyO]
      erw [AdvMachine.appVals_eval_ofFn]
      rfl
    | ROM =>
      rw [frameSim, appVals_appendOutput, ih, frame, close_pairFO, PRFSymbols.close_call,
        close_attO, AdvMachine.appVals_eval_ofApp, AdvMachine.appVals_eval_ofInput]
      erw [AdvMachine.eval_comp, AttackerFn.comp, Ty.appVals_postcomp, ih, hatt]
      rw [leak, Vec.rv_snoc, PRFSymbols.denote_hashOracle]
      rfl

/-- At any two fixed positions before corruption, recovery from the public frame is bounded
by the schedule for the composed attacker. The two positions need no ordering. -/
theorem Schedule.frame_le (s : Schedule) (C : AdvClass M) (env : Env (Kind.Value M) [])
    (η : ℕ) (hatt : ∀ r, att.eval η r = M.att η (Att.att : decl.Att) r)
    (hU : M.UniformSampler msg) (hf : FstPair M) {ε : ENNReal}
    (hε : ∀ y, Pr{let r ← $ᵗ (M.Coin η msg)}[M.sample η msg r = y] ≤ ε)
    (secret publicFrame : List Step) (g : AdvMachine M [frm] msg)
    (hfit : s.Fits C env η secret (g.comp (frameSim att publicFrame))) :
    deduceAdv g.eval (VecRV.single ((P.close (frame publicFrame)).denote (fullInterp M C) env))
        ((P.close (ck secret)).denote (fullInterp M C) env) η ≤
      s.budget η hU ε secret (g.comp (frameSim att publicFrame)) := by
  refine le_trans ?_ (s.secrecy_le C env η hU hf hε secret _ hfit)
  unfold deduceAdv
  refine prEvent_mono _ _ _ fun ρ hρ => ?_
  erw [AdvMachine.eval_comp, AttackerFn.comp, Ty.appVals_postcomp,
    frameSim_eq att C env η hatt]
  exact hρ

/-- The same recovery bound for the registers of one incremental execution. The schedule
bounds the reduction machines. The honest program has the separate charge `Cost.charge_compile`. -/
theorem Schedule.executed_le (s : Schedule) (C : AdvClass M) (env : Env (Kind.Value M) [])
    (η : ℕ) (hatt : ∀ r, att.eval η r = M.att η (Att.att : decl.Att) r)
    (hU : M.UniformSampler msg) (hf : FstPair M) {ε : ENNReal}
    (hε : ∀ y, Pr{let r ← $ᵗ (M.Coin η msg)}[M.sample η msg r = y] ≤ ε)
    (h : List Step) (g : AdvMachine M [frm] msg)
    (hfit : s.Fits C env η h (g.comp (frameSim att h))) :
    Pr{let ρ ← $ᵗ (M.Tape η)}[
      g.eval η ρ.1 (Cost.run (Cost.answer ρ) (Cost.compile ρ h)).view =
        (Cost.run (Cost.answer ρ) (Cost.compile ρ h)).key] ≤
      s.budget η hU ε h (g.comp (frameSim att h)) := by
  refine le_trans ?_ (s.frame_le att C env η hatt hU hf hε h h g hfit)
  unfold deduceAdv
  refine prEvent_mono _ _ _ fun ρ hρ => ?_
  rw [Cost.run_compile ρ C env h] at hρ
  exact hρ

end Interop.Squirrel.Chain
