/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import Examples.ElGamal.Generic
public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.CutLift

/-! # Generic adversaries in the multi-query ElGamal game

Group elements are represented by handles. The left/right interface reads message handles
with a zero default and appends both ciphertext components to the adversary's table.
-/

public section

open OracleComp OracleSpec GroupModel
open scoped ENNReal

namespace elGamalAsymmEnc

variable {F G : Type}

/-- A generic group computation with private coins and a left/right oracle on message handles. -/
abbrev GenericAdversary (F : Type) :=
  OracleComp (spec F groupSig + (unifSpec + (Handle × Handle →ₒ Handle × Handle))) Bool

namespace GenericAdversary

/-- Forward private coins and left/right queries, appending the returned ciphertext components
in order. Each response receives fresh handles. -/
@[expose, simps -isSimp] def queryImpl [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [SampleableType G] (gen : G) :
    QueryImpl (unifSpec + (Handle × Handle →ₒ Handle × Handle))
      (StateT (Tbl (fun _ : Unit => G))
        (OracleComp (elGamalAsymmEnc F G gen).IND_CPA_oracleSpec)) where
  toFun
  | .inl n => fun tbl => do
      let u ← (elGamalAsymmEnc F G gen).IND_CPA_oracleSpec.query (.inl n)
      pure (u, tbl)
  | .inr mm => fun tbl => do
      let c ← (elGamalAsymmEnc F G gen).IND_CPA_oracleSpec.query
        (.inr (lookup tbl () mm.1, lookup tbl () mm.2))
      pure (((tbl ()).length, (tbl ()).length + 1), append (append tbl () c.1) () c.2)

/-- Interpret a generic computation on `[gen, pk]` as the IND-CPA adversary of `elGamalAsymmEnc`. -/
@[expose] def toAdversary [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
    (gen : G) (A : GenericAdversary F) : (elGamalAsymmEnc F G gen).IND_CPA_Adversary :=
  fun pk => Prod.fst <$> run (Model.group G) (fun _ => id) (queryImpl gen) A
    (fun _ => [gen, pk])

/-- Interpreting handles preserves the number of left/right calls, even for repeated or
out-of-range message handles. -/
theorem makesAtMostQueries_toAdversary [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
    (gen : G) (A : GenericAdversary F) (q : ℕ)
    (hq : IsQueryBoundP A (· matches .inr (.inr _)) q) :
    (A.toAdversary gen).MakesAtMostQueries q := by
  intro pk
  rw [toAdversary, isQueryBoundP_map_iff]
  apply hq.simulateQ_run_of_step
  · rintro (t | (n | mm)) ht tbl
    · simp at ht
    · simp at ht
    · simp [QueryImpl.add_apply_inr, queryImpl, StateT.run]
  · rintro (t | (n | mm)) ht tbl
    · cases t <;> exact isQueryBoundP_pure _ _ _
    · simp [QueryImpl.add_apply_inr, queryImpl, StateT.run]
    · simp at ht

/-! ## The step at a cut -/

private abbrev HandlePair := Handle × Handle

private abbrev Translation := Tbl (fun _ : Unit => Handle)

private def translate (z : Handle) (τ : Translation) (mm : HandlePair) : HandlePair :=
  ((τ ()).getD mm.1 z, (τ ()).getD mm.2 z)

private def record (τ : Translation) (c : HandlePair) : HandlePair × Translation :=
  (((τ ()).length, (τ ()).length + 1), append (append τ () c.1) () c.2)

private def encrypt [SampleableType F] (m : Handle) :
    OracleComp (genSpec F groupSig) HandlePair := do
  let r ← simulateQ ⟨fun n => liftM ((genSpec F groupSig).query (.inr n))⟩ ($ᵗ F)
  let c₁ ← (genSpec F groupSig).query (.inl (.smul () r 0))
  let pad ← (genSpec F groupSig).query (.inl (.smul () r 1))
  let c₂ ← (genSpec F groupSig).query (.inl (.add () m pad))
  pure (c₁, c₂)

/-- The left/right queries of a generic adversary. -/
private abbrev IsLR (t : (spec F groupSig + (unifSpec + (HandlePair →ₒ HandlePair))).Domain) :
    Prop :=
  t matches .inr (.inr _)

/-- Run a generic adversary on private handles: group operations act through the handle
translation, coins are forwarded, and a left/right query is answered by fresh handles for an
encryption of its left message if `b` holds and of its right message otherwise. -/
private def simImpl [SampleableType F] (z : Handle) (b : Bool) :
    QueryImpl (spec F groupSig + (unifSpec + (HandlePair →ₒ HandlePair)))
      (StateT Translation (OracleComp (genSpec F groupSig))) where
  toFun
  | .inl t => virtualizeImpl (fun _ => z) (.inl t)
  | .inr (.inl n) => fun τ => do
      let u ← (genSpec F groupSig).query (.inr n)
      pure (u, τ)
  | .inr (.inr mm) => fun τ => do
      let c ← encrypt (F := F) (if b then (translate z τ mm).1 else (translate z τ mm).2)
      pure (record τ c)

/-- The message pair of a left/right query at the head of a computation, and zero handles for any
other computation. -/
private def headPair : GenericAdversary F → HandlePair :=
  OracleComp.construct (C := fun _ => HandlePair) (fun _ => (0, 0))
    (fun t _ _ => match t with
      | .inr (.inr mm) => mm
      | _ => (0, 0))

/-- What is left of a computation with a left/right query at its head once that query is answered
by `cc`. Any other computation is unchanged. -/
private def afterHead (cc : HandlePair) : GenericAdversary F → GenericAdversary F :=
  OracleComp.construct (C := fun _ => GenericAdversary F) pure
    (fun t oa _ => match t, oa with
      | .inr (.inr _), oa => oa cc
      | t, oa => (liftM (OracleSpec.query t) >>= oa :
          OracleComp (spec F groupSig + (unifSpec + (HandlePair →ₒ HandlePair))) Bool))

/-- The generic one-time adversary at left/right query `k`. It cuts the adversary before that
query (`OracleComp.cutAt`) and runs the cut on private handles, answering left/right queries by
encryptions of their left messages. It submits the translated message pair of the query at the
cut, if there is one, and runs what is left on fresh ciphertext handles, answering later
left/right queries by encryptions of their right messages. The private translation hides
intermediate encryption values and supplies zero for invalid handles. -/
def step [Zero F] [SampleableType F] (A : GenericAdversary F) (k : ℕ) :
    GenericOneTimeAdversary F where
  State := Handle × (GenericAdversary F × Tbl (fun _ : Unit => Handle))
  chooseMessages := do
    let z ← (genSpec F groupSig).query (.inl (.smul () 0 0))
    let r ← (simulateQ (simImpl z true) (cutAt IsLR k A)).run fun _ => [0, 1]
    pure ((translate z r.2 (headPair r.1)).1, (translate z r.2 (headPair r.1)).2, z, r)
  distinguish state a b :=
    (simulateQ (simImpl state.1 false)
      (afterHead (record state.2.2 (a, b)).1 state.2.1)).run' (record state.2.2 (a, b)).2

private theorem encrypt_bound [SampleableType F] (m : Handle) :
    IsQueryBoundP (encrypt (F := F) m) (fun i => isGroupOp i = true) 3 := by
  have hc : IsQueryBoundP
      (simulateQ ⟨fun n => liftM ((genSpec F groupSig).query (.inr n))⟩ ($ᵗ F))
      (fun i => isGroupOp i = true) 0 :=
    isQueryBoundP_simulateQ_zero _ (fun n => by
      erw [isQueryBoundP_query_iff]; simp [isGroupOp])
  unfold encrypt
  apply isQueryBoundP_bind (m := 3) hc
  intro r _
  erw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr (by simp), fun a => ?_⟩
  erw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr (by simp [isGroupOp]), fun b => ?_⟩
  erw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by simp [isGroupOp]), fun _ => isQueryBoundP_pure _ _ _⟩

private theorem groupStep_bound [SampleableType F] (z : Handle) (b : Bool)
    (t : Query F groupSig) (τ : Translation) :
    IsQueryBoundP ((simImpl z b (.inl t)).run τ) (fun i => isGroupOp i = true)
      (if t.isOp then 1 else 0) := by
  change IsQueryBoundP ((virtualizeImpl (fun _ => z) (.inl t)).run τ) _ _
  cases t <;> simp [virtualizeImpl, StateT.run, isGroupOp, Query.isOp]

private theorem sim_bound [SampleableType F] (z : Handle) (b : Bool) {α : Type}
    (B : OracleComp (spec F groupSig + (unifSpec + (HandlePair →ₒ HandlePair))) α) (qₒ q : ℕ)
    (hₒ : IsQueryBoundP B (fun i => isGroupOp i = true) qₒ)
    (hq : IsQueryBoundP B (· matches .inr (.inr _)) q) (τ : Translation) :
    IsQueryBoundP ((simulateQ (simImpl z b) B).run τ) (fun i => isGroupOp i = true)
      (qₒ + 3 * q) := by
  induction B using OracleComp.inductionOn generalizing qₒ q τ with
  | pure a => simp
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hₒ hq
    rw [simulateQ_query_bind, StateT.run_bind]
    rcases t with t | (n | mm)
    · have hb := isQueryBoundP_bind (groupStep_bound z b t τ)
        (fun r _ => ih r.1 _ _ (hₒ.2 r.1) (hq.2 r.1) r.2)
      exact hb.mono (by simp only [isGroupOp] at *; split <;> grind)
    · change IsQueryBoundP (liftM ((genSpec F groupSig).query (.inr n)) >>= fun u =>
        (simulateQ (simImpl z b) (cont u)).run τ) _ _
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (by simp [isGroupOp]), fun u => ?_⟩
      exact ih u _ _ (hₒ.2 u) (hq.2 u) τ
    · change IsQueryBoundP
        ((do
          let c ← encrypt (F := F) (if b then (translate z τ mm).1 else (translate z τ mm).2)
          pure (record τ c)) >>= fun r => (simulateQ (simImpl z b) (cont r.1)).run r.2) _ _
      have hpos : 0 < q := by simpa using hq.1
      simp only [bind_assoc, pure_bind]
      exact (isQueryBoundP_bind (encrypt_bound _) fun c _ =>
        ih _ _ _ (hₒ.2 _) (hq.2 _) _).mono (by simp [isGroupOp]; omega)

/-- Answering the head left/right query keeps every query bound. -/
private theorem isQueryBoundP_afterHead (cc : HandlePair)
    {p : (spec F groupSig + (unifSpec + (HandlePair →ₒ HandlePair))).Domain → Prop}
    [DecidablePred p] {rest : GenericAdversary F} {n : ℕ} (h : IsQueryBoundP rest p n) :
    IsQueryBoundP (afterHead cc rest) p n := by
  induction rest using OracleComp.inductionOn with
  | pure b => exact h
  | query_bind t ob _ =>
      rcases t with t | (u | mm)
      · exact h
      · exact h
      · rw [isQueryBoundP_query_bind_iff] at h
        exact (h.2 cc).mono (by split <;> omega)

/-- Message selection uses at most the original operation budget plus three operations per
preceding left/right query and one operation to create a private zero handle. For `k < q` this
is at most `qₒ + 3 * q`. -/
theorem isQueryBoundP_step_chooseMessages [Zero F] [SampleableType F]
    (A : GenericAdversary F) (qₒ q k : ℕ)
    (hₒ : IsQueryBoundP A (fun i => isGroupOp i = true) qₒ) (hk : k < q) :
    IsQueryBoundP (A.step k).chooseMessages (fun i => isGroupOp i = true) (qₒ + 3 * q) := by
  change IsQueryBoundP (liftM ((genSpec F groupSig).query (.inl (.smul () 0 0))) >>= _) _ _
  erw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr (by omega), fun z => ?_⟩
  refine (isQueryBoundP_bind (sim_bound z true _ qₒ k (isQueryBoundP_cutAt hₒ IsLR k)
    (isQueryBoundP_cutAt_self IsLR k A) _) (m := 0) fun _ _ => isQueryBoundP_pure _ _ _).mono ?_
  simp [isGroupOp]
  omega

/-- What is left of the adversary at a reachable cut retains the original operation and
left/right bounds. Consequently the second phase uses at most `qₒ + 3 * q` group operations, for
any challenge handles, without a budget hypothesis on unreachable states. -/
theorem isQueryBoundP_step_distinguish [Zero F] [SampleableType F]
    (A : GenericAdversary F) (qₒ q k : ℕ)
    (hₒ : IsQueryBoundP A (fun i => isGroupOp i = true) qₒ)
    (hq : IsQueryBoundP A (· matches .inr (.inr _)) q)
    (out : Handle × Handle × (A.step k).State) (hout : out ∈ support (A.step k).chooseMessages)
    (a b : Handle) :
    IsQueryBoundP ((A.step k).distinguish out.2.2 a b)
      (fun i => isGroupOp i = true) (qₒ + 3 * q) := by
  change out ∈ support (liftM ((genSpec F groupSig).query (.inl (.smul () 0 0))) >>= _) at hout
  erw [mem_support_bind_iff] at hout
  obtain ⟨z, _, hout⟩ := hout
  erw [mem_support_bind_iff] at hout
  obtain ⟨r, hr, hout⟩ := hout
  erw [mem_support_pure_iff] at hout
  subst out
  have hc := mem_support_of_mem_support_simulateQ_run _ _ _ hr
  exact (isQueryBoundP_map_iff _ _ _).2 (sim_bound z false _ qₒ q
    (isQueryBoundP_afterHead _ (isQueryBoundP_of_mem_support_cutAt hₒ hc))
    (isQueryBoundP_afterHead _ (isQueryBoundP_of_mem_support_cutAt hq hc)) _)

/-- The extracted generic one-time adversary has unconditional advantage at most twice the
quadratic generic DDH bound. Each phase uses `qₒ + 3 * q` operations; the DDH reduction and its
initial table account for the additional seven entries in the collision bound. -/
theorem oneTimeAdvantage_step_toOneTime_le [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
    {gen : G} (hg : Function.Bijective (· • gen : F → G))
    (A : GenericAdversary F) (qₒ q k : ℕ)
    (hₒ : IsQueryBoundP A (fun i => isGroupOp i = true) qₒ)
    (hq : IsQueryBoundP A (· matches .inr (.inr _)) q) (hk : k < q) :
    AsymmEncAlg.IND_CPA_OneTime_Advantage (elGamalAsymmEnc F G gen)
      ProbCompRuntime.probComp ((A.step k).toOneTime gen) ≤
        2 * ((3 * (2 * (qₒ + 3 * q) + 7).choose 2 : ℕ) / (Fintype.card F : ℝ≥0∞)) := by
  simpa only [two_mul] using oneTimeAdvantage_toOneTime_le hg (A.step k)
    (qₒ + 3 * q) (qₒ + 3 * q)
    (isQueryBoundP_step_chooseMessages A qₒ q k hₒ hk)
    (isQueryBoundP_step_distinguish A qₒ q k hₒ hq)

private def readPair [Zero G] (tbl : Tbl (fun _ : Unit => G)) (p : HandlePair) : G × G :=
  (lookup tbl () p.1, lookup tbl () p.2)

/-- The handle pair and table after a ciphertext is appended to the table. -/
private def realRecord (T : Tbl (fun _ : Unit => G)) (c : G × G) :
    HandlePair × Tbl (fun _ : Unit => G) :=
  (((T ()).length, (T ()).length + 1), append (append T () c.1) () c.2)

/-! ## The real handler -/

section RealExecution

variable [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
  [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]

/-- The handler through which `toAdversary` runs a generic adversary: group operations act on the
table, and coins and left/right queries go to the IND-CPA oracles. -/
private abbrev realImpl (gen : G) :
    QueryImpl (spec F groupSig + (unifSpec + (HandlePair →ₒ HandlePair)))
      (StateT (Tbl (fun _ : Unit => G))
        (OracleComp (elGamalAsymmEnc F G gen).IND_CPA_oracleSpec)) :=
  impl (Model.group (F := F) G) (fun _ => id)
    (OracleComp (elGamalAsymmEnc F G gen).IND_CPA_oracleSpec) + queryImpl (F := F) gen

private theorem realImpl_run_group (gen : G) (t : Query F groupSig)
    (T : Tbl (fun _ : Unit => G)) :
    (realImpl (F := F) gen (.inl t)).run T =
      pure ((impl (Model.group (F := F) G) (fun _ => id) Id t).run T) := by
  cases t <;> rfl

private theorem realImpl_run_coin (gen : G) (u : ℕ) (T : Tbl (fun _ : Unit => G)) :
    (realImpl (F := F) gen (.inr (.inl u))).run T =
      liftM ((elGamalAsymmEnc F G gen).IND_CPA_oracleSpec.query (.inl u)) >>= fun v =>
        pure (v, T) :=
  rfl

private theorem realImpl_run_lr (gen : G) (mm : HandlePair) (T : Tbl (fun _ : Unit => G)) :
    (realImpl (F := F) gen (.inr (.inr mm))).run T =
      liftM ((elGamalAsymmEnc F G gen).IND_CPA_oracleSpec.query (.inr (readPair T mm))) >>=
        fun c => pure (realRecord T c) :=
  rfl

/-- Forwarding a left/right query makes one challenge query. -/
private theorem callsExactlyP_realImpl_run_lr (gen : G) (mm : HandlePair)
    (T : Tbl (fun _ : Unit => G)) :
    ((realImpl (F := F) gen (.inr (.inr mm))).run T).CallsExactlyP
      (AsymmEncAlg.IND_CPA_isChallenge (M := G)) 1 := by
  rw [realImpl_run_lr]
  exact callsExactlyP_query_bind_of_pos (spec := (elGamalAsymmEnc F G gen).IND_CPA_oracleSpec)
    (p := AsymmEncAlg.IND_CPA_isChallenge) (t := Sum.inr (readPair T mm)) rfl
    fun _ => callsExactlyP_pure _ _

/-- The real handler makes one challenge query for each left/right query and none for the
others. -/
private theorem callsExactlyP_realImpl_run (gen : G)
    (t : (spec F groupSig + (unifSpec + (HandlePair →ₒ HandlePair))).Domain)
    (T : Tbl (fun _ : Unit => G)) :
    ((realImpl (F := F) gen t).run T).CallsExactlyP (AsymmEncAlg.IND_CPA_isChallenge (M := G))
      (if IsLR t then 1 else 0) := by
  rcases t with t | (u | mm)
  · rw [realImpl_run_group]
    exact callsExactlyP_pure _ _
  · rw [realImpl_run_coin]
    exact callsExactlyP_query_bind_of_not (spec := (elGamalAsymmEnc F G gen).IND_CPA_oracleSpec)
      (t := Sum.inl u) Bool.false_ne_true fun _ => callsExactlyP_pure _ _
  · exact callsExactlyP_realImpl_run_lr gen mm T

end RealExecution

/-! ## Read-back invariants -/

private def ValidPair (T : Tbl (fun _ : Unit => G)) (p : HandlePair) : Prop :=
  p.1 < (T ()).length ∧ p.2 < (T ()).length

private structure SimInv [Zero G] (gen pk : G) (z : Handle) (τ : Translation)
    (T : Tbl (fun _ : Unit => G)) : Prop where
  wf : WellFormed (fun _ => z) τ T
  keyLen : 1 < (T ()).length
  generator : lookup T () 0 = gen
  publicKey : lookup T () 1 = pk

private theorem ValidPair.mono {T T' : Tbl (fun _ : Unit => G)} {p : HandlePair}
    (h : ValidPair T p) (hp : T () <+: T' ()) : ValidPair T' p :=
  ⟨lt_of_lt_of_le h.1 hp.length_le, lt_of_lt_of_le h.2 hp.length_le⟩

private theorem SimInv.mono [Zero G] {gen pk : G} {z : Handle} {τ : Translation}
    {T T' : Tbl (fun _ : Unit => G)} (h : SimInv gen pk z τ T)
    (hp : T () <+: T' ()) : SimInv gen pk z τ T' := by
  refine ⟨?_, lt_of_lt_of_le h.keyLen hp.length_le, ?_, ?_⟩
  · intro u
    cases u
    exact ⟨fun a ha => lt_of_lt_of_le ((h.wf ()).1 a ha) hp.length_le,
      lt_of_lt_of_le (h.wf ()).2.1 hp.length_le,
      (lookup_eq_of_prefix () hp z (h.wf ()).2.1).trans (h.wf ()).2.2⟩
  · exact (lookup_eq_of_prefix () hp 0 (lt_trans Nat.zero_lt_one h.keyLen)).trans h.generator
  · exact (lookup_eq_of_prefix () hp 1 h.keyLen).trans h.publicKey

private theorem translate_valid [Zero G] {z : Handle} {τ : Translation}
    {T : Tbl (fun _ : Unit => G)} (h : WellFormed (fun _ => z) τ T)
    (mm : HandlePair) : ValidPair T (translate z τ mm) := by
  have hb (a : Handle) : (τ ()).getD a z < (T ()).length := by
    by_cases ha : a < (τ ()).length
    · simpa [List.getD_eq_getElem?_getD, ha] using
        (h ()).1 _ (List.getElem_mem ha)
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt ha)] using
          (h ()).2.1
  exact ⟨hb mm.1, hb mm.2⟩

private theorem translate_read [Zero G] {z : Handle} {τ : Translation}
    {T : Tbl (fun _ : Unit => G)} (h : WellFormed (fun _ => z) τ T)
    (mm : HandlePair) :
    readPair T (translate z τ mm) = readPair (readBack τ T) mm :=
  Prod.ext (lookup_readBack (z := fun _ => z) () (h ()).2.2 mm.1).symm
    (lookup_readBack (z := fun _ => z) () (h ()).2.2 mm.2).symm

/-- The handle that a simulated left/right query encrypts is in range, and it stores the message
that the real handler encrypts. -/
private theorem translate_select [Zero G] {z : Handle} {τ : Translation}
    {T : Tbl (fun _ : Unit => G)} (h : WellFormed (fun _ => z) τ T) (mm : HandlePair)
    (b : Bool) :
    (if b then (translate z τ mm).1 else (translate z τ mm).2) < (T ()).length ∧
      lookup T () (if b then (translate z τ mm).1 else (translate z τ mm).2) =
        if b then (readPair (readBack τ T) mm).1 else (readPair (readBack τ T) mm).2 := by
  cases b
  · exact ⟨(translate_valid h mm).2, congrArg Prod.snd (translate_read h mm)⟩
  · exact ⟨(translate_valid h mm).1, congrArg Prod.fst (translate_read h mm)⟩

private theorem record_read [Zero G] (τ : Translation) (T : Tbl (fun _ : Unit => G))
    (c : HandlePair) :
    ((record τ c).1, readBack (record τ c).2 T) = realRecord (readBack τ T) (readPair T c) := by
  apply Prod.ext
  · simp [record, realRecord, readBack]
  · funext u
    cases u
    simp [record, realRecord, readPair, readBack, append]

private theorem record_inv [Zero G] {gen pk : G} {z : Handle} {τ : Translation}
    {T : Tbl (fun _ : Unit => G)} (h : SimInv gen pk z τ T) (c : HandlePair)
    (hc : ValidPair T c) : SimInv gen pk z (record τ c).2 T := by
  refine ⟨?_, h.keyLen, h.generator, h.publicKey⟩
  intro u
  cases u
  refine ⟨?_, (h.wf ()).2⟩
  intro a ha
  simp only [record, append, Function.update_self, List.mem_append, List.mem_singleton] at ha
  rcases ha with (ha | rfl) | rfl
  · exact (h.wf ()).1 a ha
  · exact hc.1
  · exact hc.2

private theorem fresh_record_read [Zero G]
    {gen pk : G} {z : Handle} {τ : Translation} {T T' : Tbl (fun _ : Unit => G)}
    (h : SimInv gen pk z τ T) (hp : T () <+: T' ()) (c : HandlePair) :
    ((record τ c).1, readBack (record τ c).2 T') = realRecord (readBack τ T) (readPair T' c) := by
  rw [record_read, readBack_prefix h.wf fun _ => hp]

private theorem fresh_record_inv [Zero G]
    {gen pk : G} {z : Handle} {τ : Translation} {T T' : Tbl (fun _ : Unit => G)}
    (h : SimInv gen pk z τ T) (hp : T () <+: T' ()) (c : HandlePair)
    (hc : ValidPair T' c) : SimInv gen pk z (record τ c).2 T' :=
  record_inv (h.mono hp) c hc

section GroupSteps

variable [Field F] [AddCommGroup G] [Module F G]

private def groupResult [DecidableEq G] (z : Handle) (t : Query F groupSig) (τ : Translation)
    (T : Tbl (fun _ : Unit => G)) :
    ((spec F groupSig).Range t × Translation) × Tbl (fun _ : Unit => G) :=
  run (Model.group G) (fun _ => id) (m := Id) ⟨fun _ => pure 0⟩
    ((virtualizeImpl (fun _ => z) (.inl t)).run τ) T

private theorem runGen_groupStep [DecidableEq G] [SampleableType F] (z : Handle) (b : Bool)
    (t : Query F groupSig) (τ : Translation) (T : Tbl (fun _ : Unit => G)) :
    runGen (Model.group G) (fun _ => id) ((simImpl z b (.inl t)).run τ) T =
      pure (groupResult z t τ T) := by
  cases t <;> rfl

private theorem groupResult_inv [DecidableEq G] {gen pk : G} {z : Handle} {τ : Translation}
    {T : Tbl (fun _ : Unit => G)} (h : SimInv gen pk z τ T) (t : Query F groupSig) :
    SimInv gen pk z (groupResult z t τ T).1.2 (groupResult z t τ T).2 := by
  have hs : groupResult z t τ T ∈ support (runGen (Model.group (F := F) G) (fun _ => id)
      ((virtualizeImpl (fun _ => z) (.inl t)).run τ) T) := by
    cases t <;> change _ ∈ support (pure _ : ProbComp _) <;> rw [mem_support_pure_iff] <;> rfl
  have hv := h.mono (runGen_extends (Model.group G) (fun _ => id) _ T _ hs ())
  exact ⟨virtualize_step_wellFormed (Model.group (F := F) G) (fun _ => id) h.wf (.inl t) _ hs,
    hv.keyLen, hv.generator, hv.publicKey⟩

private theorem groupResult_read [DecidableEq G] {gen pk : G} {z : Handle} {τ : Translation}
    {T : Tbl (fun _ : Unit => G)} (h : SimInv gen pk z τ T) (t : Query F groupSig) :
    ((groupResult z t τ T).1.1, readBack (groupResult z t τ T).1.2 (groupResult z t τ T).2) =
      (impl (Model.group (F := F) G) (fun _ => id) Id t).run (readBack τ T) := by
  have hv := runGen_virtualize (Model.group (F := F) G) (fun _ => id)
    (liftM ((genSpec F groupSig).query (.inl t))) h.wf
  have he : (pure ((impl (Model.group (F := F) G) (fun _ => id) Id t).run (readBack τ T)) :
      ProbComp _) = pure ((groupResult z t τ T).1.1,
        readBack (groupResult z t τ T).1.2 (groupResult z t τ T).2) := by
    cases t <;> exact hv
  exact ((pure_inj _ _).mp he).symm

private theorem runGen_liftCoins [DecidableEq G] {α : Type} (A : ProbComp α)
    (T : Tbl (fun _ : Unit => G)) :
    runGen (Model.group (F := F) G) (fun _ => id)
      (simulateQ ⟨fun n => liftM ((genSpec F groupSig).query (.inr n))⟩ A) T =
        (fun a => (a, T)) <$> A := by
  induction A using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind n cont ih =>
      rw [simulateQ_query_bind, runGen_bind]
      change (((fun a => (a, T)) <$> liftM (unifSpec.query n)) >>= _) = _
      erw [bind_map_left]
      simp only [map_bind]
      congr 1
      funext a
      exact ih a

private def cipherResult (T : Tbl (fun _ : Unit => G)) (m : Handle) (r : F) :
    HandlePair × Tbl (fun _ : Unit => G) :=
  (((T ()).length, (T ()).length + 2),
    append (append (append T () (r • lookup T () 0)) () (r • lookup T () 1)) ()
      (lookup T () m + r • lookup T () 1))

private theorem runGen_encrypt [DecidableEq G] [SampleableType F] (T : Tbl (fun _ : Unit => G))
    (m : Handle) (hm : m < (T ()).length) (hkey : 1 < (T ()).length) :
    runGen (Model.group (F := F) G) (fun _ => id) (encrypt m) T =
      (fun r => cipherResult T m r) <$> ($ᵗ F) := by
  rw [encrypt, runGen_bind, runGen_liftCoins, bind_map_left, map_eq_bind_pure_comp]
  congr 1
  funext r
  erw [runGen_bind]
  change (pure ((T ()).length, append T () (r • lookup T () 0)) >>= _) = _
  erw [pure_bind, runGen_bind]
  change (pure (((append T () (r • lookup T () 0)) ()).length,
    append (append T () (r • lookup T () 0)) ()
      (r • lookup (append T () (r • lookup T () 0)) () 1)) >>= _) = _
  rw [lookup_eq_of_prefix () (extends_append T () _ ()) 1 hkey]
  erw [pure_bind, runGen_bind]
  let T₁ := append T () (r • lookup T () 0)
  let T₂ := append T₁ () (r • lookup T () 1)
  have hp₁ : T () <+: T₁ () := extends_append T () _ ()
  have hp₂ : T₁ () <+: T₂ () := extends_append T₁ () _ ()
  change (pure ((T₂ ()).length,
    append T₂ () (lookup T₂ () m + lookup T₂ () (T₁ ()).length)) >>= _) = _
  rw [lookup_eq_of_prefix () (hp₁.trans hp₂) m hm]
  have hpad : lookup T₂ () (T₁ ()).length = r • lookup T () 1 := by
    simp [T₂, lookup, append]
  rw [hpad]
  erw [pure_bind]
  change pure (((T ()).length, (T₂ ()).length),
    append T₂ () (lookup T () m + r • lookup T () 1)) =
      (pure (cipherResult T m r) : ProbComp _)
  simp [cipherResult, T₂, T₁, append]

private theorem cipherResult_prefix (T : Tbl (fun _ : Unit => G)) (m : Handle) (r : F) :
    T () <+: (cipherResult T m r).2 () := by
  exact (extends_append T () _ ()).trans
    ((extends_append (append T () _) () _ ()).trans
      (extends_append (append (append T () _) () _) () _ ()))

private theorem cipherResult_valid (T : Tbl (fun _ : Unit => G)) (m : Handle) (r : F) :
    ValidPair (cipherResult T m r).2 (cipherResult T m r).1 := by
  simp [ValidPair, cipherResult, append]

private theorem cipherResult_read (T : Tbl (fun _ : Unit => G)) (m : Handle) (r : F) :
    readPair (cipherResult T m r).2 (cipherResult T m r).1 =
      (r • lookup T () 0, lookup T () m + r • lookup T () 1) := by
  simp [readPair, cipherResult, append, lookup, List.getD_eq_getElem?_getD]

private theorem runGen_simImpl_coin [DecidableEq G] [SampleableType F] (z : Handle) (b : Bool)
    (u : ℕ) (τ : Translation) (T : Tbl (fun _ : Unit => G)) :
    runGen (Model.group (F := F) G) (fun _ => id) ((simImpl z b (.inr (.inl u))).run τ) T =
      liftM (unifSpec.query u) >>= fun v => pure ((v, τ), T) := by
  change runGen (Model.group G) (fun _ => id)
    (liftM ((genSpec F groupSig).query (.inr u)) >>= fun v => pure (v, τ)) T = _
  rw [runGen_bind]
  change ((fun v => (v, T)) <$> liftM (unifSpec.query u)) >>= _ = _
  erw [bind_map_left]

private theorem runGen_simImpl_lr [DecidableEq G] [SampleableType F] {gen pk : G} {z : Handle}
    {τ : Translation} {T : Tbl (fun _ : Unit => G)} (h : SimInv gen pk z τ T) (b : Bool)
    (mm : HandlePair) :
    runGen (Model.group (F := F) G) (fun _ => id) ((simImpl z b (.inr (.inr mm))).run τ) T =
      ($ᵗ F) >>= fun r =>
        pure (record τ (cipherResult T
          (if b then (translate z τ mm).1 else (translate z τ mm).2) r).1,
          (cipherResult T (if b then (translate z τ mm).1 else (translate z τ mm).2) r).2) := by
  change runGen (Model.group G) (fun _ => id)
    (encrypt (if b then (translate z τ mm).1 else (translate z τ mm).2) >>= fun c =>
      pure (record τ c)) T = _
  rw [runGen_bind, runGen_encrypt T _ (translate_select h.wf mm b).1 h.keyLen, bind_map_left]
  rfl

/-- Every output of a computation run on private handles keeps the read-back invariant. -/
private theorem sim_post [DecidableEq G] [SampleableType F] (gen pk : G) (z : Handle) (b : Bool)
    {α : Type}
    (B : OracleComp (spec F groupSig + (unifSpec + (HandlePair →ₒ HandlePair))) α)
    (τ : Translation) (T : Tbl (fun _ : Unit => G)) (h : SimInv gen pk z τ T)
    (r : (α × Translation) × Tbl (fun _ : Unit => G))
    (hr : r ∈ support (runGen (Model.group G) (fun _ => id)
      ((simulateQ (simImpl z b) B).run τ) T)) :
    SimInv gen pk z r.1.2 r.2 := by
  induction B using OracleComp.inductionOn generalizing τ T r with
  | pure a =>
      change r ∈ support (pure ((a, τ), T) : ProbComp _) at hr
      rw [mem_support_pure_iff] at hr
      subst r
      exact h
  | query_bind t cont ih =>
      rw [ProgramLogic.run_simulateQ_query_bind, runGen_bind, mem_support_bind_iff] at hr
      obtain ⟨s, hs, hr⟩ := hr
      rcases t with t | (u | mm)
      · rw [runGen_groupStep, mem_support_pure_iff] at hs
        subst s
        exact ih _ _ _ (groupResult_inv h t) r hr
      · rw [runGen_simImpl_coin, mem_support_bind_iff] at hs
        obtain ⟨v, -, hs⟩ := hs
        rw [mem_support_pure_iff] at hs
        subst s
        exact ih v τ T h r hr
      · rw [runGen_simImpl_lr h, mem_support_bind_iff] at hs
        obtain ⟨a, -, hs⟩ := hs
        rw [mem_support_pure_iff] at hs
        subst s
        exact ih _ _ _ (fresh_record_inv h (cipherResult_prefix T _ a) _
          (cipherResult_valid T _ a)) r hr

end GroupSteps

section Simulation

variable [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
  [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]

/-- Running a computation on private handles and reading the table back through the translation
is running it through the real handler, with left/right queries answered by the oracle at the same
bit. -/
private theorem sim_read (gen pk : G) (z : Handle) (b : Bool) {α : Type}
    (B : OracleComp (spec F groupSig + (unifSpec + (HandlePair →ₒ HandlePair))) α)
    (τ : Translation) (T : Tbl (fun _ : Unit => G)) (h : SimInv gen pk z τ T) :
    (fun r => (r.1.1, readBack r.1.2 r.2)) <$>
        runGen (Model.group G) (fun _ => id) ((simulateQ (simImpl z b) B).run τ) T =
      simulateQ ((elGamalAsymmEnc F G gen).IND_CPA_queryImpl pk b)
        ((simulateQ (realImpl gen) B).run (readBack τ T)) := by
  induction B using OracleComp.inductionOn generalizing τ T with
  | pure a => rfl
  | query_bind t cont ih =>
      rw [ProgramLogic.run_simulateQ_query_bind, ProgramLogic.run_simulateQ_query_bind,
        runGen_bind, map_bind, simulateQ_bind]
      rcases t with t | (u | mm)
      · rw [runGen_groupStep, pure_bind, realImpl_run_group, simulateQ_pure, pure_bind,
          ← groupResult_read h t]
        exact ih _ _ _ (groupResult_inv h t)
      · rw [runGen_simImpl_coin, realImpl_run_coin]
        simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
          AsymmEncAlg.IND_CPA_queryImpl_apply_inl]
        exact bind_congr fun v => ih v τ T h
      · obtain ⟨-, hl⟩ := translate_select h.wf mm b
        rw [runGen_simImpl_lr h, realImpl_run_lr]
        simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
          AsymmEncAlg.IND_CPA_queryImpl_apply_inr, elGamalAsymmEnc_encrypt, bind_map_left]
        refine bind_congr fun r => ?_
        have hp := cipherResult_prefix T
          (if b then (translate z τ mm).1 else (translate z τ mm).2) r
        have he := fresh_record_read h hp (cipherResult T
          (if b then (translate z τ mm).1 else (translate z τ mm).2) r).1
        rw [cipherResult_read, h.generator, h.publicKey, hl] at he
        rw [← he]
        exact ih _ _ _ (fresh_record_inv h hp _ (cipherResult_valid T _ r))

end Simulation

section GameEquality

open OracleComp.ProgramLogic

variable [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
  [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]

/-- For each public key and fixed challenge bit, the generic one-time step is the cut of the
induced multi-query adversary before its left/right query `k`: the left oracle answers before the
cut, the bit's oracle at it, and the right oracle after it. -/
theorem wp_step_branch (gen pk : G) (A : GenericAdversary F) (k : ℕ) (bit : Bool)
    (post : Bool → ℝ≥0∞) :
    wp (do
      let out ← ((A.step k).toOneTime gen).chooseMessages pk
      let c ← (elGamalAsymmEnc F G gen).encrypt pk (if bit then out.1 else out.2.1)
      ((A.step k).toOneTime gen).distinguish out.2.2 c) post =
    cutValue ((elGamalAsymmEnc F G gen).IND_CPA_queryImpl pk true)
      ((elGamalAsymmEnc F G gen).IND_CPA_queryImpl pk bit)
      ((elGamalAsymmEnc F G gen).IND_CPA_queryImpl pk false)
      AsymmEncAlg.IND_CPA_isChallenge k (A.toAdversary gen pk) post := by
  have hi : SimInv gen pk 2 (fun _ => [0, 1]) (fun _ => [gen, pk, 0]) := by
    constructor <;> simp [WellFormed, lookup]
  -- The cut of the real run is read back from the simulation of the cut of the adversary.
  have hR : cutValue ((elGamalAsymmEnc F G gen).IND_CPA_queryImpl pk true)
      ((elGamalAsymmEnc F G gen).IND_CPA_queryImpl pk bit)
      ((elGamalAsymmEnc F G gen).IND_CPA_queryImpl pk false)
      AsymmEncAlg.IND_CPA_isChallenge k (A.toAdversary gen pk) post =
      wp (runGen (Model.group G) (fun _ => id)
        ((simulateQ (simImpl 2 true) (cutAt IsLR k A)).run fun _ => [0, 1])
          fun _ => [gen, pk, 0]) fun r =>
        cutValue ((elGamalAsymmEnc F G gen).IND_CPA_queryImpl pk true)
          ((elGamalAsymmEnc F G gen).IND_CPA_queryImpl pk bit)
          ((elGamalAsymmEnc F G gen).IND_CPA_queryImpl pk false)
          AsymmEncAlg.IND_CPA_isChallenge 0
          ((simulateQ (realImpl gen) r.1.1).run (readBack r.1.2 r.2)) fun a => post a.1 := by
    change cutValue _ _ _ _ k (Prod.fst <$> (simulateQ (realImpl (F := F) gen) A).run
      (readBack (fun _ : Unit => [0, 1]) (fun _ : Unit => [gen, pk, 0]))) post = _
    rw [cutValue_map, cutValue_run_simulateQ_eq_wp_cutAt _ _ _ _ _ IsLR
      (callsExactlyP_realImpl_run gen), ← sim_read gen pk 2 true _ _ _ hi, wp_map]
    rfl
  rw [hR]
  simp only [GenericOneTimeAdversary.toOneTime, step, bind_map_left]
  erw [runGen_bind]
  change wp ((pure (2, append (fun _ : Unit => [gen, pk]) ()
      ((0 : F) • lookup (fun _ => [gen, pk]) () 0)) >>= _) >>= _) post = _
  have hz : append (fun _ : Unit => [gen, pk]) ()
      ((0 : F) • lookup (fun _ => [gen, pk]) () 0) = fun _ => [gen, pk, 0] := by
    funext u
    cases u
    simp [append]
  rw [hz]
  erw [pure_bind, runGen_bind]
  simp only [bind_assoc, wp_bind, runGen_pure, wp_pure]
  refine wp_congr_of_support _ fun r hs => ?_
  have h := sim_post gen pk 2 true _ _ _ hi r hs
  have hc := mem_support_of_mem_support_simulateQ_run _ _ _
    (mem_support_of_mem_support_simulateQ_run _ _ _ hs)
  obtain ⟨⟨rest, τ⟩, T⟩ := r
  rcases eq_pure_or_query_bind_of_mem_support_cutAt hc with ⟨b, rfl⟩ | ⟨t, ht, ob, rfl⟩
  · -- The adversary stops before the cut.
    simp [afterHead, runGen_pure]
  · rcases t with t | (u | mm)
    · simp at ht
    · simp at ht
    -- The cut stops at a left/right query.
    · have hm := translate_read h.wf mm
      simp only [headPair, afterHead, construct_query_bind]
      rw [cutValue_run_simulateQ_query_bind_of_lt _ _ _ _ _
          (callsExactlyP_realImpl_run_lr gen mm _) ob Nat.zero_lt_one, realImpl_run_lr,
        cutValue_query_bind_zero _ _ _ AsymmEncAlg.IND_CPA_isChallenge
          (t := Sum.inr (readPair (readBack τ T) mm)) rfl]
      simp only [simulateQ_pure, wp_pure, AsymmEncAlg.IND_CPA_queryImpl_apply_inr]
      rw [← hm]
      refine congrArg (wp _) (funext fun c => ?_)
      have hp : T () <+: (append (append T () c.1) () c.2) () :=
        (extends_append T () _ ()).trans (extends_append (append T () _) () _ ())
      have hv : readPair (append (append T () c.1) () c.2)
          ((T ()).length, (T ()).length + 1) = c := by
        simp [readPair, append, lookup, List.getD_eq_getElem?_getD]
      have he := fresh_record_read h hp ((T ()).length, (T ()).length + 1)
      rw [hv] at he
      have hi' := fresh_record_inv h hp ((T ()).length, (T ()).length + 1)
        (by simp [ValidPair, append])
      rw [← he, ← sim_read gen pk 2 false _ _ _ hi', wp_map, wp_map, StateT.run'_eq]
      simp only [runGen, run, simulateQ_map, StateT.run_map, wp_map]
      rfl

end GameEquality

/-- The multi-query advantage of the induced adversary is at most the sum of the one-time
advantages of the generic steps, whenever its handle-level left/right calls satisfy the syntactic
query budget. -/
theorem advantage_toAdversary_le_sum_step [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
    (gen : G) (A : GenericAdversary F) (q : ℕ)
    (hq : IsQueryBoundP A (· matches .inr (.inr _)) q) :
    (elGamalAsymmEnc F G gen).IND_CPA_Advantage (A.toAdversary gen) ≤
      ∑ k ∈ Finset.range q,
        AsymmEncAlg.IND_CPA_OneTime_Advantage (elGamalAsymmEnc F G gen)
          ProbCompRuntime.probComp ((A.step k).toOneTime gen) :=
  AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_of_cutValue (A.toAdversary gen) q
    (makesAtMostQueries_toAdversary gen A q hq) (fun k => (A.step k).toOneTime gen) fun k b => by
      unfold AsymmEncAlg.IND_CPA_OneTime_Experiment
      rw [ProgramLogic.wp_bind]
      exact congrArg (ProgramLogic.wp _) (funext fun x => wp_step_branch gen x.1 A k b _)

end GenericAdversary

/-- A generic adversary making at most `qₒ` group operations and `q` left/right calls has
unconditional multi-query IND-CPA advantage at most `q` times the generic one-time bound.
Each hybrid step uses at most `qₒ + 3 * q` operations in each phase: simulated encryptions
cost three operations. The two phases and seven setup entries give the collision-table size;
the factor three is the generic DDH collision bound, and the factor two converts DDH distance
to one-time IND-CPA advantage. -/
theorem IND_CPA_Advantage_toAdversary_le [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
    {gen : G} (hg : Function.Bijective (· • gen : F → G))
    (A : GenericAdversary F) (qₒ q : ℕ)
    (hₒ : IsQueryBoundP A (fun i => isGroupOp i = true) qₒ)
    (hq : IsQueryBoundP A (· matches .inr (.inr _)) q) :
    (elGamalAsymmEnc F G gen).IND_CPA_Advantage (A.toAdversary gen) ≤
      q * (2 * ((3 * (2 * (qₒ + 3 * q) + 7).choose 2 : ℕ) / (Fintype.card F : ℝ≥0∞))) := by
  refine (GenericAdversary.advantage_toAdversary_le_sum_step gen A q hq).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range q,
        2 * ((3 * (2 * (qₒ + 3 * q) + 7).choose 2 : ℕ) / (Fintype.card F : ℝ≥0∞)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact GenericAdversary.oneTimeAdvantage_step_toOneTime_le hg A qₒ q k hₒ hq
        (Finset.mem_range.mp hk)
    _ = _ := by simp

end elGamalAsymmEnc
