/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Interop.Squirrel.Chain
public import PolyFun.IPFunctor.Scoped.CostD.Cost
public import PolyFun.IPFunctor.Scoped.CostD.Erasure

/-!
# Costed execution of the first-order ratchet fragment

Run a fixed history once, carrying the current key and frame. Each event prepares one
message, calls the keyed hash, then commits the output. The register holding the message
is overwritten by the reply. The hash handler preserves the other registers.

The two output registers agree on every tape with the separate Squirrel terms `ck` and
`frame`. The cost is for this incremental program, starting with sampled values. A local
price must cover the whole local operation, including any call to the attacker symbol.
-/

public section

namespace Interop.Squirrel.Chain.Cost

open IPFunctor IPFunctor.ScopedSignature

/-- A single ground type with unary local operations. -/
abbrev ground (X : Type) : CostD.Ground where
  G := Unit
  den _ := X
  Prim _ _ := X → X
  apply f := f

/-- A request takes a register file and returns one with the reply in the message register. -/
abbrev effect (X : Type) : CostD.Effect (ground X) := ⟨Unit, fun _ => (), fun _ => ()⟩

/-- The closed first-order programs used for the ratchet. -/
abbrev Program (X : Type) := CostD.Tm (effect X) [] (.base ())

variable {X : Type}

/-- Each event is one call between two local operations. -/
@[expose] def event (before after : X → X) (t : Program X) : Program X :=
  CostD.Tm.prim (E := effect X) (g := ()) after
    (CostD.Tm.query () (CostD.Tm.prim (E := effect X) (g := ()) before t))

/-- Execute the untimed program with a deterministic reply function. -/
@[expose] def run (answer : X → X) (t : Program X) : X :=
  PFunctor.FreeM.liftM (P := (effect X).toPFunctor) (m := Id)
    (fun q => answer q.2) (t.den Env.empty)

private theorem den_prim (f : X → X) (t : Program X) :
    (CostD.Tm.prim (E := effect X) (g := ()) (h := ()) f t).den Env.empty =
      (t.den Env.empty >>= fun x => pure (f x)) := rfl

private theorem den_query (t : Program X) :
    (CostD.Tm.query (E := effect X) () t).den Env.empty =
      (t.den Env.empty >>= fun x => PFunctor.FreeM.lift (P := (effect X).toPFunctor) ⟨(), x⟩) :=
  rfl

/-- The denotation runs the argument once before making the call. -/
theorem run_event (answer before after : X → X) (t : Program X) :
    run answer (event before after t) = after (answer (before (run answer t))) := by
  unfold run event
  erw [den_prim, den_query, den_prim]
  simp only [PFunctor.FreeM.liftM_bind,
    PFunctor.FreeM.liftM_pure]
  rfl

/-- Charge a uniform upper bound for each local operation. -/
@[expose] def price (X : Type) (localCost : ENat) : CostD.Price (ground X) ENat :=
  ⟨0, fun _ _ => localCost⟩

/-- Worst-case cost of the timed program, with separate local and request prices. -/
@[expose] noncomputable def charge (localCost hashCost : ENat) (t : Program X) : ENat :=
  CostD.Tm.cost (fun _ => hashCost) (price X localCost) t Env.empty

private theorem charge_prim (l q : ENat) (f : X → X) (t : Program X) :
    charge l q (CostD.Tm.prim (E := effect X) (g := ()) (h := ()) f t) ≤ charge l q t + l :=
  (CostD.Tm.cost_prim_le (E := effect X) (fun _ => q) (price X l) Env.empty
    (g := ()) (h := ()) f t).trans
    (add_le_add_right (iSup_le fun _ => le_rfl) _)

private theorem charge_query (l q : ENat) (t : Program X) :
    charge l q (CostD.Tm.query (E := effect X) () t) ≤ charge l q t + q :=
  (CostD.Tm.cost_query_le (E := effect X) (fun _ => q) (price X l) Env.empty () t).trans
    (add_le_add_right (iSup_le fun _ => le_rfl) _)

/-- One step adds two local charges and one hash charge. -/
theorem charge_event (l q : ENat) (before after : X → X) (t : Program X) :
    charge l q (event before after t) ≤ charge l q t + (l + q + l) := by
  rw [← add_assoc, ← add_assoc]
  exact (charge_prim l q after _).trans (add_le_add_left
    ((charge_query l q _).trans (add_le_add_left (charge_prim l q before t) _)) _)

/-- Working storage at a single security parameter. -/
structure Registers (M : Model decl) (η : ℕ) where
  /-- Current secret. -/
  key : msg.Value M.carrier η
  /-- Current public outputs. -/
  view : frm.Value M.carrier η
  /-- Argument or reply of the pending call. -/
  data : msg.Value M.carrier η

variable {M : Model decl} {η : ℕ} (ρ : M.Tape η)

/-- Form the next request from the current frame and, at an update, the key. -/
@[expose] def prepare (step : Step) (r : Registers M η) : Registers M η :=
  let x := M.att η (Att.att : decl.Att) ρ.1 r.view
  match step with
  | .A => { r with data := M.fn η (Fn.pair : decl.Fn _) r.key x }
  | .ROM => { r with data := x }

/-- Hash just the message register, using the same key on the entire tape. -/
@[expose] def answer (r : Registers M η) : Registers M η :=
  { r with data := M.fn η P.hOf r.data (P.keyVal M η ρ.2) }

/-- An update stores the reply privately. A public query adds it to the frame. -/
@[expose] def commit (step : Step) (r : Registers M η) : Registers M η :=
  let empty := M.fn η (Fn.empty : decl.Fn _)
  let append := M.fn η (Fn.pairF : decl.Fn _) r.view
  match step with
  | .A => ⟨r.data, append empty, empty⟩
  | .ROM => ⟨r.key, append r.data, empty⟩

/-- Compile the oldest event first. The initial secret is supplied by the tape. -/
@[expose] def compile : List Step → Program (Registers M η)
  | [] => CostD.Tm.lit (E := effect (Registers M η)) ()
      ⟨M.nameAt (Name.s : decl.Name _ _) (Fn.idx : decl.Fn _) η ρ,
      M.fn η (Fn.emptyF : decl.Fn _), M.fn η (Fn.empty : decl.Fn _)⟩
  | step :: h => event (prepare ρ step) (commit step) (compile h)

/-- Erasing all local ticks recovers the free program, before choosing a hash handler. -/
theorem erase_compile (h : List Step) (l : ENat) :
    CostD.erase (CostD.Tm.eval (price _ l) (compile ρ h) Env.empty) =
      (compile ρ h).den Env.empty :=
  CostD.Tm.erase_eval_closed _ _

/-- Both projections of a single run have the closed Squirrel meanings on this tape. -/
theorem run_compile (C : AdvClass M) (env : Env (Kind.Value M) []) (h : List Step) :
    run (answer ρ) (compile ρ h) =
      ⟨(P.close (ck h)).denote (fullInterp M C) env η ρ,
       (P.close (frame h)).denote (fullInterp M C) env η ρ, M.fn η (Fn.empty : decl.Fn _)⟩ := by
  induction h with
  | nil =>
    rw [compile, ck, frame, close_emptyF, close_sO]
    rfl
  | cons step h ih =>
    rw [compile, run_event, ih]
    cases step with
    | A =>
      rw [ck, frame, PRFSymbols.close_call, close_pairO, input, close_attO, close_pairFO,
        close_emptyO]
      rfl
    | ROM =>
      rw [ck, frame, close_pairFO, PRFSymbols.close_call, close_attO]
      rfl

/-- A linear bound for arbitrary local and hash charges. -/
theorem charge_compile (h : List Step) (l q : ENat) :
    charge l q (compile ρ h) ≤ h.length * (l + q + l) := by
  induction h with
  | nil =>
    rw [compile, charge, CostD.Tm.cost_lit]
    exact zero_le
  | cons step h ih =>
    rw [compile, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (charge_event _ _ _ _ _).trans (add_le_add_left ih _)

/-- Charging only requests bounds the number of keyed hash calls. -/
theorem queries_le (h : List Step) : charge 0 1 (compile ρ h) ≤ h.length := by
  simpa using charge_compile ρ h 0 1

/-- Charging each local operation and each request one unit gives three units per event. -/
theorem unitCost_le (h : List Step) : charge 1 1 (compile ρ h) ≤ h.length * (3 : ENat) := by
  simpa only [show (1 : ENat) + 1 + 1 = 3 by norm_num] using charge_compile ρ h 1 1

end Interop.Squirrel.Chain.Cost
