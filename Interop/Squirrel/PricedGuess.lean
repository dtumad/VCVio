/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Interop.Squirrel.Pullback
public import PolyFun.IPFunctor.Scoped.CostD.Tree
public import PolyFun.PFunctor.Handler.Stateful.Charge

/-!
# A priced implementation of oracle guessing

The handler counts down only on queries to the distinguished input. It retains the chosen
argument while the client continues, so the erased program agrees with selecting from the
whole log even for adaptive clients. Time charges include the client's ticks and all requests,
including tape reads. The guessing multiplier belongs to the security inequality.
-/

public section

namespace Interop.Squirrel.PricedGuess

open IPFunctor.ScopedSignature OracleComp OracleSpec PFunctor.FreeM
open PFunctor (FreeM)
open IPFunctor.CostD

variable {B : Type} {D : Decl B} {M : Model D} {η : ℕ} {Γ Δ : List (Ty B)}
  {a b β : Ty B} {α X : Type} {ι : Type} {spec : OracleSpec ι}

/-- Ticks record local work. Ordinary requests, including tape reads, cost one each. -/
abbrev Code (spec : OracleSpec ι) := FreeM (Ticked spec.toPFunctor ℕ)

/-- Count local work and requests. -/
@[expose] def time : ι ⊕ ℕ → ℕ := Sum.elim (fun _ => 1) id

/-- Count requests only. -/
@[expose] def requests : ι ⊕ ℕ → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

/-- A concrete program for this machine, with two independent worst-case bounds. -/
structure Priced (x : OracleComp spec α) (T N : ℕ) where
  code : Code spec α
  correct : erase code = x
  work : code.IsChargeBound time T
  calls : code.IsChargeBound requests N

/-- Waiting for an index or retaining the argument found at that index. -/
abbrev Cursor (X : Type) := ℕ ⊕ X

/-- A tape read or unrelated input leaves the cursor unchanged. -/
@[expose] def advance (s : Cursor X) (arg : Option X) : Cursor X :=
  match s, arg with
  | .inl 0, some x => .inr x
  | .inl (j + 1), some _ => .inl j
  | _, _ => s

/-- The index is zero-based. -/
@[expose] def select (s : Cursor X) (xs : List X) : Option X :=
  s.elim (fun i => xs[i]?) some

theorem select_step (s : Cursor X) (arg : Option X) (xs : List X) :
    select (advance s arg) xs = select s (arg.toList ++ xs) := by
  rcases s with (_ | j) | x <;> cases arg <;> rfl

/-- Pay `r` for forwarding and tracking one request. A client tick passes through once. -/
@[expose] def monitor (pick : ι → Option X) (r : ℕ) :
    PFunctor.Handler.Stateful (Code spec) (Cursor X) (Ticked spec.toPFunctor ℕ)
  | .inl i => fun s => do
      let _ ← tick r
      let y ← call i
      pure (y, advance s (pick i))
  | .inr w => fun s => do
      let _ ← tick w
      pure (PUnit.unit, s)

/-- Pay for a single run and charge the monitor per request. -/
@[expose] def overhead (r : ℕ) : ℕ × ℕ →+o ℕ where
  toFun p := p.1 + p.2 * r
  map_zero' := by simp
  map_add' a b := by simp [add_mul]; ac_rfl
  monotone' _ _ h := add_le_add h.1 (Nat.mul_le_mul_right _ h.2)

theorem monitor_cost (pick : ι → Option X) (r : ℕ) :
    (monitor (spec := spec) pick r).WithinCharge time
      (overhead r ∘ fun i => (time i, requests i)) := by
  rintro (i | w) s
  · change (FreeM.liftBind (P := Ticked spec.toPFunctor ℕ) (.inr r) fun _ =>
      FreeM.liftBind (P := Ticked spec.toPFunctor ℕ) (.inl i) fun y =>
        (pure (y, advance s (pick i)) : Code spec _)).IsChargeBound time (1 + 1 * r)
    simp [time, add_comm]
  · change (FreeM.liftBind (P := Ticked spec.toPFunctor ℕ) (.inr w) fun _ =>
      (pure (PUnit.unit, s) : Code spec _)).IsChargeBound time (w + 0 * r)
    simp [time]

/-- At the end the cursor selects exactly the indexed argument of the original query log. -/
theorem erase_monitor (pick : ι → Option X) (r : ℕ) (x : Code spec α) (s : Cursor X) :
    (fun p => (p.1, select p.2 [])) <$> erase ((monitor pick r).run x s) =
      (fun p => (p.1, select s (p.2.filterMap fun e => pick e.1))) <$>
        (ofFreeM (spec := spec) (erase x)).withQueryLog := by
  induction x using FreeM.rec generalizing s with
  | pure a => simp [ofFreeM]
  | liftBind i f ih =>
    rw [PFunctor.Handler.Stateful.run_liftBind]
    rcases i with i | w
    · change (fun p => (p.1, select p.2 [])) <$>
        erase (tick r >>= fun _ => call i >>= fun y =>
          (monitor pick r).run (f y) (advance s (pick i))) =
        (fun p => (p.1, select s (p.2.filterMap fun e => pick e.1))) <$>
          ((liftM (spec.query i) : OracleComp spec _) >>= fun y =>
            ofFreeM (erase (f y))).withQueryLog
      rw [withQueryLog, ← show loggingOracle =
        (QueryImpl.ofLift spec (OracleComp spec)).withLogging from rfl,
        run_simulateQ_loggingOracle_query_bind]
      simp only [erase_bind, erase_tick, _root_.map_bind]
      refine congrArg (fun k => (liftM (spec.query i) : OracleComp spec _) >>= k) ?_
      funext y
      rw [ih, withQueryLog, Functor.map_map]
      cases h : pick i <;> simp [h, select_step] <;> rfl
    · exact ih PUnit.unit s

/-! ## Relabelling and tape reads -/

/-- Relabel the inputs and pass through tape reads and ticks. -/
@[expose] def route (ρ : Renaming Γ Δ) :
    (i : (Ticked (M.Iface η Γ).toPFunctor ℕ).A) →
      Code (M.Iface η Δ) ((Ticked (M.Iface η Γ).toPFunctor ℕ).B i)
  | .inl (.inl i) => call (P := (M.Iface η Δ).toPFunctor) (.inl i)
  | .inl (.inr ⟨τ, x, q⟩) => call (P := (M.Iface η Δ).toPFunctor) (.inr ⟨τ, ρ τ x, q⟩)
  | .inr w => tick w

theorem erase_route (ρ : Renaming Γ Δ) (x : Code (M.Iface η Γ) α) :
    erase (x.liftM (route ρ)) =
      simulateQ (Handler.fwd ρ).impl (ofFreeM (spec := M.Iface η Γ) (erase x)) := by
  induction x using FreeM.rec with
  | pure => rfl
  | liftBind i k ih =>
    change erase (route ρ i >>= fun y => (k y).liftM (route ρ)) = _
    rw [erase_bind]
    rcases i with (i | ⟨τ, j, q⟩) | w
    · exact congrArg (fun f => (Machine.read (M := M) (η := η) (τs := Δ) i) >>= f) (funext ih)
    · exact congrArg (fun f =>
        (Machine.ask (M := M) (η := η) (τs := Δ) ⟨τ, ρ τ j, q⟩) >>= f) (funext ih)
    · exact ih PUnit.unit

theorem route_bound (ρ : Renaming Γ Δ) (w : ℕ → ℕ) {x : Code (M.Iface η Γ) α} {n : ℕ}
    (hx : x.IsChargeBound (Sum.elim (fun _ => 1) w) n) :
    (x.liftM (route ρ)).IsChargeBound (Sum.elim (fun _ => 1) w) n := by
  refine hx.liftM _ ?_
  rintro ((i | ⟨τ, j, q⟩) | z) <;> simp [route, call, tick]

/-- Embed a computation whose only priced operations are its requests. -/
@[expose] def embed (x : OracleComp spec α) : Code spec α :=
  x.toFreeM.liftM (fun i => call i)

theorem erase_embed (x : OracleComp spec α) : erase (embed x) = x := by
  induction x using FreeM.rec with
  | pure => rfl
  | liftBind i k ih =>
    change erase (call i >>= fun y => embed (k y)) = _
    rw [erase_bind]
    exact congrArg (fun f => (liftM (spec.query i) : OracleComp spec _) >>= f) (funext ih)

theorem embed_bound {x : OracleComp spec α} {n : ℕ}
    (hx : x.toFreeM.IsChargeBound (fun _ => 1) n) :
    (embed x).IsChargeBound time n := by
  refine hx.liftM _ ?_
  intro i
  simp [call, time]

theorem read_cost (n k : ℕ) :
    (Machine.readBits (M := M) (η := η) (τs := Γ) n k).toFreeM.IsChargeBound (fun _ => 1) k := by
  induction k generalizing n with
  | zero => exact isChargeBound_pure _
  | succ k ih =>
    have hr : (Machine.read (M := M) (η := η) (τs := Γ) n).toFreeM.IsChargeBound
        (fun _ => 1) 1 := by
      change (FreeM.lift (P := (M.Iface η Γ).toPFunctor) (.inl n)).IsChargeBound _ _
      simp
    refine IsChargeBound.mono (B := 1 + k) ?_ (by omega)
    refine IsChargeBound.bind (B₂ := k) hr ?_
    intro x
    refine IsChargeBound.mono (B := k + 0) ?_ (by simp)
    exact (ih (n + 1)).bind (fun _ => isChargeBound_pure _)

/-- The fallback only reads the model's coins. A ground sample needs no input arguments. -/
theorem sample_cost (ha : a.IsGround) :
    ((Machine.sampler (M := M) a ((Ty.isGround_iff_order_eq_zero.1 ha).trans_le zero_le_one))
      η).toFreeM.IsChargeBound (fun _ => 1) (M.coinLen η a) := by
  cases a with
  | arrow => exact ha.elim
  | bool | base =>
    unfold Machine.sampler
    refine IsChargeBound.bind_of_le (L := M.coinLen η _) (read_cost _ _) le_rfl ?_
    intro c s hs
    exact hs

/-! ## The priced guessing program -/

/-- Prices at one security parameter. The first covers decoding the bits, the second covers
dispatch, renaming and cursor updates, and the last covers projection or local sampling.
All actual tape and input requests are charged separately. -/
structure Price where
  index : ℕ
  step : ℕ
  finish : ℕ

/-- The price on the longest path includes the fallback tape reads. -/
@[expose] def Price.bound (π : Price) (k T N coins : ℕ) : ℕ :=
  (π.index + k) + (T + N * π.step) + (π.finish + coins)

/-- Read the index bits and charge their local decoding cost. -/
@[expose] def start (π : Price) (off k : ℕ) : Code (M.Iface η Γ) (Fin k → Bool) := do
  let _ ← tick π.index
  embed (Machine.readBits off k)

/-- Use the fallback only if the selected query never occurred. -/
@[expose] def finish (π : Price) (hit : X → α) (fallback : Code spec α)
    (chosen : Option X) : Code spec α := do
  let _ ← tick π.finish
  chosen.elim fallback (fun x => pure (hit x))

/-- Read the index, forward the client once, and inspect the final cursor. -/
@[expose] def guess {Y : Type} (π : Price) (off k : ℕ)
    (pick : ℕ ⊕ M.InQuery η Γ → Option X) (hit : X → Y)
    (x : Code (M.Iface η Γ) α) (fallback : Code (M.Iface η Γ) Y) : Code (M.Iface η Γ) Y :=
  start π off k >>= fun bits =>
    (monitor pick π.step).run x (.inl (bitsEquiv k bits).val) >>= fun r =>
      finish π hit fallback (select r.2 [])

theorem guess_cost {Y : Type} (π : Price) (off k : ℕ)
    (pick : ℕ ⊕ M.InQuery η Γ → Option X) (hit : X → Y)
    {x : Code (M.Iface η Γ) α} {d : Code (M.Iface η Γ) Y} {T N coins : ℕ}
    (ht : x.IsChargeBound time T) (hn : x.IsChargeBound requests N)
    (hd : d.IsChargeBound time coins) :
    (guess π off k pick hit x d).IsChargeBound time (π.bound k T N coins) := by
  refine PFunctor.Handler.Stateful.runReduction_isChargeBound
    (setup := start π off k) (h := fun _ => monitor pick π.step)
    (finish := fun _ r => finish π hit d (select r.2 []))
    (A := π.index + k) (F := π.finish + coins)
    (fun bits => .inl (bitsEquiv k bits).val) (overhead π.step) ?_
    (fun _ => monitor_cost pick π.step) (isChargeBound_prod_iff.mpr ⟨ht, hn⟩) ?_
  · refine IsChargeBound.bind (x := tick π.index) (f := fun _ => embed
      (Machine.readBits (M := M) (η := η) (τs := Γ) off k)) ?_
      (fun _ => embed_bound (read_cost _ _))
    simp [tick, time]
  · intro bits p
    refine IsChargeBound.bind (x := tick π.finish)
      (f := fun _ => (select p.2 []).elim d (fun v => pure (hit v))) ?_ ?_
    · simp [tick, time]
    · intro u
      cases select p.2 [] with
      | none => exact hd
      | some v => exact isChargeBound_pure _

theorem erase_guess {Y : Type} (π : Price) (off k : ℕ)
    (pick : ℕ ⊕ M.InQuery η Γ → Option X) (hit : X → Y)
    (x : Code (M.Iface η Γ) α) (d : Code (M.Iface η Γ) Y) :
    erase (guess π off k pick hit x d) =
      (Machine.readBits off k >>= fun bits =>
        (ofFreeM (spec := M.Iface η Γ) (erase x)).withQueryLog >>= fun r =>
          ((r.2.filterMap fun e => pick e.1)[(bitsEquiv k bits).val]?).elim
            (erase d) (fun y => pure (hit y))) := by
  have hf (o : Option X) : erase (finish π hit d o) =
      o.elim (erase d) (fun y => pure (hit y)) := by
    cases o <;> rfl
  unfold guess
  rw [erase_bind]
  have hs : erase (start (M := M) (η := η) (Γ := Γ) π off k) = Machine.readBits off k :=
    erase_embed _
  rw [hs]
  refine congrArg (fun f => FreeM.bind (Machine.readBits (M := M) (η := η) (τs := Γ) off k) f)
    (funext fun bits => ?_)
  have hm := erase_monitor pick π.step x (.inl (bitsEquiv k bits).val)
  have hh := congrArg (fun z => z >>= fun r => r.2.elim (erase d) (fun y => pure (hit y))) hm
  simp only [bind_map_left] at hh
  rw [erase_bind]
  simp only [hf]
  exact hh

/-! ## Rw-Oracle -/

variable {T N : ℕ} {g : AdvMachine M (Γ ++ [.arrow a b]) β}

/-- A priced implementation of a specific free program, including the equality on erasure. -/
structure Implementation (x : OracleComp spec α) (budget : ℕ) where
  code : Code spec α
  correct : erase code = x
  work : code.IsChargeBound time budget

/-- The two changes of input order are pure relabellings. Only the client's original queries
enter the cursor, so neither the index reads nor the fallback can be selected. -/
def implement (π : Price) (ha : a.IsGround) (hβ : β.IsGround) (p q : Polynomial ℕ)
    (x : Priced (g η) T N) :
    Implementation (g.rwGuess p q ha hβ η)
      (π.bound (Nat.clog 2 (q.eval η)) T N (M.coinLen η a)) where
  code :=
    (guess π (p.eval η) (Nat.clog 2 (q.eval η))
      (M.firstArg (σ := .arrow a b) (Γ := Γ ++ a.args))
      (fun args => Ty.apply (args _ .zero) (Ty.groundArgs ha))
      (x.code.liftM (route (Machine.oracleFirst Γ (.arrow a b) hβ a.args)))
      ((embed (Machine.sampler (M := M) a
        ((Ty.isGround_iff_order_eq_zero.1 ha).trans_le zero_le_one) η)).liftM
          (route (fun _ y => .succ (y.weakenMany Γ))))).liftM
      (route (Machine.firstLast Γ (.arrow a b) a.args))
  correct := by
    rw [erase_route, erase_guess, erase_route, erase_route, x.correct, erase_embed]
    rfl
  work := by
    apply route_bound _ id
    refine guess_cost _ _ _ _ _ (route_bound _ id x.work)
      (route_bound _ (fun _ => 0) x.calls) ?_
    exact route_bound _ id (embed_bound (sample_cost ha))

/-! ## Security and work on the same tests -/

open PFunctor (WeightedPullback)

section Composition

variable {U V W Z : Type}

/-- A bound for one source test, with an implementation obligation for every demanded role.
Weights and residuals affect the score. The predicate `work` prices each role separately. -/
structure Certified (f : WeightedPullback ENNReal U V) (v : V) (value : ENNReal)
    (score : U → ENNReal) (work : U → Prop) : Prop where
  bound : value ≤ f.bound score v
  covers : ∀ i ∈ (f.weights v).support, work i

/-- Only reachable intermediate tests have to satisfy the second step's hypotheses. -/
theorem Certified.comp {f : WeightedPullback ENNReal U V} {g : WeightedPullback ENNReal W U}
    {v : V} {value : ENNReal} {p : U → ENNReal} {q : W → ENNReal}
    {mid : U → Prop} {work : W → Prop} (h : Certified f v value p mid)
    (next : ∀ i ∈ (f.weights v).support, mid i → Certified g i (p i) q work) :
    Certified (f.comp g) v value q work := by
  constructor
  · rw [WeightedPullback.bound_comp]
    refine h.bound.trans (add_le_add le_rfl ?_)
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (next i hi (h.covers i hi)).bound zero_le
  · intro j hj
    by_contra hn
    apply Finsupp.mem_support_iff.mp hj
    simp only [WeightedPullback.comp, Finsupp.linearCombination_apply, Finsupp.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    have hz : g.weights i j = 0 := by
      by_contra hne
      exact hn ((next i hi (h.covers i hi)).covers j (Finsupp.mem_support_iff.mpr hne))
    simp [hz]

/-- Translate the success branch and retain the earlier disagreement as a separate test. -/
@[expose] noncomputable def left (f : WeightedPullback ENNReal U V) :
    WeightedPullback ENNReal (U ⊕ Z) (V ⊕ Z) where
  weights := Sum.elim (fun v => (f.weights v).mapDomain Sum.inl)
    (fun z => Finsupp.single (.inr z) 1)
  residual := Sum.elim f.residual (fun _ => 0)

theorem Certified.left {f : WeightedPullback ENNReal U V}
    {v : V} {value : ENNReal} {p : U → ENNReal} {work : U → Prop}
    (h : Certified f v value p work) (e : Z → ENNReal) (extra : Z → Prop) :
    Certified (PricedGuess.left f) (.inl v) value (Sum.elim p e) (Sum.elim work extra) := by
  constructor
  · simpa only [WeightedPullback.bound, PricedGuess.left, Sum.elim_inl,
      Finsupp.linearCombination_mapDomain, Function.comp_def] using h.bound
  · intro i hi
    let emb : U ↪ U ⊕ Z := ⟨Sum.inl, Sum.inl_injective⟩
    change i ∈ ((f.weights v).mapDomain emb).support at hi
    rw [Finsupp.support_mapDomain_embedding] at hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
    exact h.covers u hu

theorem keep {f : WeightedPullback ENNReal U V}
    {p : U → ENNReal} {work : U → Prop} {e : Z → ENNReal} {extra : Z → Prop}
    {z : Z} (hz : extra z) :
    Certified (left f) (.inr z) (e z) (Sum.elim p e) (Sum.elim work extra) := by
  constructor
  · simp [left, WeightedPullback.bound, Finsupp.linearCombination_single]
  · intro i hi
    change i ∈ (Finsupp.single (Sum.inr (α := U) z) (1 : ENNReal)).support at hi
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hi)
    exact hz

end Composition

variable (ha : a.IsGround) (hβ : β.IsGround) (π : Price) (p q : Polynomial ℕ)
    (u : VecRV M Γ) (v : RV M β) (o o' o'' : RV M (.arrow a b))

/-- The probability of disagreement at the point returned by a guessing machine. -/
@[expose] noncomputable def disagreement (η : ℕ)
    (k : AdvMachine M (Γ ++ [.arrow a b]) a) : ENNReal :=
  Pr{let ρ ← $ᵗ (M.Tape η)}[
    o η ρ (Ty.appVals (k.eval η ρ.1) (VecRV.snoc u o η ρ)) ≠
      o' η ρ (Ty.appVals (k.eval η ρ.1) (VecRV.snoc u o η ρ))]

/-- The client keeps its two budgets. Each disagreement test gets the single-run budget. -/
@[expose] def obligations (M : Model D) (Γ : List (Ty B)) (a b β : Ty B) (π : Price)
    (q : Polynomial ℕ) (η T N : ℕ) :
    (AdvMachine M (Γ ++ [.arrow a b]) β ⊕ AdvMachine M (Γ ++ [.arrow a b]) a) → Prop :=
  Sum.elim (fun f => Nonempty (Priced (f η) T N)) (fun k =>
    Nonempty (Implementation (k η) (π.bound (Nat.clog 2 (q.eval η)) T N (M.coinLen η a))))

/-- The security and price claims use the same attacker, guess and security parameter. -/
theorem certify (x : Priced (g η) T N)
    (hg : Machine.ReadsBelow g fun n => p.eval n) (hq : Machine.QueryBound g fun n => q.eval n)
    (hu : u.ReadsBelow fun n => p.eval n) (ho : o.ReadsBelow fun n => p.eval n)
    (ho' : o'.ReadsBelow fun n => p.eval n)
    (hη : p.eval η + Nat.clog 2 (q.eval η) ≤ M.lenA η) :
    Certified (oraclePullback ha hβ p q η) g (deduceAdv g.eval (VecRV.snoc u o) v η)
      (Sum.elim (fun f => deduceAdv f.eval (VecRV.snoc u o') v η) (disagreement u o o' η))
      (obligations M Γ a b β π q η T N) := by
  classical
  refine ⟨oraclePullback_le ha hβ p q η g u v o o' hg hq hu ho ho' hη, ?_⟩
  intro i hi
  simp only [oraclePullback] at hi
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h
  · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    exact ⟨x⟩
  · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    exact ⟨implement π ha hβ p q x⟩

/-- Replace the oracle twice. The two disagreement tests can have the same machine and
different environments. Each keeps its own price list and implementation proof. -/
theorem twice (π' : Price) (x : Priced (g η) T N)
    (hg : Machine.ReadsBelow g fun n => p.eval n) (hq : Machine.QueryBound g fun n => q.eval n)
    (hu : u.ReadsBelow fun n => p.eval n) (ho : o.ReadsBelow fun n => p.eval n)
    (ho' : o'.ReadsBelow fun n => p.eval n) (ho'' : o''.ReadsBelow fun n => p.eval n)
    (hη : p.eval η + Nat.clog 2 (q.eval η) ≤ M.lenA η) :
    Certified ((oraclePullback ha hβ p q η).comp (left (oraclePullback ha hβ p q η))) g
      (deduceAdv g.eval (VecRV.snoc u o) v η)
      (Sum.elim (Sum.elim (fun f => deduceAdv f.eval (VecRV.snoc u o'') v η)
        (disagreement u o' o'' η)) (disagreement u o o' η))
      (Sum.elim (obligations M Γ a b β π' q η T N) (fun k =>
        Nonempty (Implementation (k η)
          (π.bound (Nat.clog 2 (q.eval η)) T N (M.coinLen η a))))) := by
  classical
  apply (certify ha hβ π p q u v o o' x hg hq hu ho ho' hη).comp
  rintro (f | k) hi hw
  · simp only [oraclePullback] at hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h
    · have he := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
      obtain rfl := Sum.inl.inj he
      obtain ⟨xf⟩ := hw
      exact (certify ha hβ π' p q u v o' o'' xf hg hq hu ho' ho'' hη).left _ _
    · cases Finset.mem_singleton.mp (Finsupp.support_single_subset h)
  · refine keep (e := disagreement u o o' η) (z := k) ?_
    exact hw

end Interop.Squirrel.PricedGuess
