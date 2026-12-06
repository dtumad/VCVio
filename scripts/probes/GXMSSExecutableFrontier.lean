/-
Copyright (c) 2026 Matthias Meijers and Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers, Devon Tuma
-/

module
import all HashSig.GXMSS.Interval.Scheme
import all HashSig.GXMSS.Security.Interval.Reductions.SourcePartition
import all HashSig.GXMSS.Security.Interval.Reductions.MerkleGames
import all HashSig.GXMSS.Security.Interval.Reductions.ChainCollision
import all HashSig.GXMSS.Security.Interval.Reductions.ChainPrograms
import all HashSig.GXMSS.Security.Interval.Reductions.ChainHybrid
import all HashSig.GXMSS.Interval.PRFDerived.OracleQueries
import all HashSig.GXMSS.Security.Interval.Reductions.PRFDerivedOracleInteraction
import all HashSig.GXMSS.Security.Reductions.PRFDerivedOracleInteraction
import HashSig.GXMSS.Interval.FrontierCount
import HashSig.GXMSS.Interval.PRFDerived.OracleQueries
import Mathlib.Data.List.NodupEquivFin
import VCVio.EvalDist.IndepProductMeasure

/-! # Executable GXMSS frontier and full-range strategy equalities

At each height, the frontier intersects at most the two nodes neighboring the active boundaries.
The resulting list indexes both independent filler sampling and PRF queries. The final five
theorems identify the executable full-range strategies with the ones in the security bounds.
Matthias Meijers's strategy bodies come from the imported GXMSS modules.

Run `lake env lean -c /tmp/gxmss-frontier.c scripts/probes/GXMSSExecutableFrontier.lean` after
building the GXMSS security modules in this checkout.
-/

open GXMSS.IntervalMerkle OracleComp OracleSpec PRFScheme
namespace BoundaryResearch

private def nodeAt (I : Interval h) (level : Fin h) (j : Nat) : Option (Subtree.FrontierNode I) :=
  if hj : j < 2^h then
    if hf : Subtree.IsInactiveFrontier I level j then some ⟨(level.castSucc, ⟨j,hj⟩),hf⟩ else none
  else none

private def candidates (I : Interval h) (k : Fin h) : List Nat :=
  [I.first.val / 2 ^ k.val - 1, I.last.val / 2 ^ k.val + 1]

def nodes (I : Interval h) : List (Subtree.FrontierNode I) :=
  ((List.finRange h).flatMap fun k => (candidates I k).filterMap (nodeAt I k)).dedup

private theorem candidate_mem {I : Interval h} {k : Fin h} {j : Nat}
    (hf : Subtree.IsInactiveFrontier I k j) : j ∈ candidates I k := by
  let B := 2 ^ k.val
  have hB : 0 < B := by dsimp [B]; positivity
  have hp := hf.parent_not_disjoint
  simp only [Subtree.DisjointFromInterval, not_or, not_le, not_lt, pow_succ] at hp
  have hpu : I.first.val < (2*(j/2)+2)*B := by
    calc I.first.val < (j/2 + 1) * (2 ^ k.val * 2) := hp.1
         _ = _ := by dsimp [B]; ring
  have hpl : (2*(j/2))*B ≤ I.last.val := by
    calc _ = j/2 * (2 ^ k.val * 2) := by dsimp [B]; ring
         _ ≤ _ := hp.2
  rcases hf.disjoint with hl|hr
  · have hu : I.first.val < (j+2)*B :=
      hpu.trans_le (Nat.mul_le_mul_right _ (by omega))
    have he : I.first.val / B = j+1 := by
      apply Nat.div_eq_of_lt_le
      · simpa [Nat.mul_comm] using hl
      · simpa [Nat.mul_comm, Nat.add_assoc] using hu
    simp [candidates, ← show B = 2 ^ k.val from rfl, he]
  · have hj : 0 < j := by
      by_contra! hzero
      simp [show j=0 by omega] at hr
    have hl : (j-1)*B ≤ I.last.val := (Nat.mul_le_mul_right B (show j-1 ≤ 2*(j/2) by omega)).trans hpl
    have he : I.last.val / B = j-1 := by
      apply Nat.div_eq_of_lt_le
      · simpa [Nat.mul_comm] using hl
      · simpa [show j-1+1=j by omega, Nat.mul_comm] using hr
    simp [candidates, ← show B = 2 ^ k.val from rfl, he, show j-1+1=j by omega]

theorem mem_nodes {I : Interval h} (node : Subtree.FrontierNode I) : node ∈ nodes I := by
  obtain ⟨⟨level,j⟩,hf⟩ := node
  let k : Fin h := ⟨level.val, hf.height_lt⟩
  rw [nodes,List.mem_dedup,List.mem_flatMap]
  refine ⟨k,List.mem_finRange _, List.mem_filterMap.mpr ⟨j.val, candidate_mem hf, ?_⟩⟩
  simp [nodeAt,j.isLt, hf, k]

def equiv (I : Interval h) : Subtree.FrontierNode I ≃ Fin (nodes I).length :=
  (List.Nodup.getEquivOfForallMemList _ (List.nodup_dedup _) mem_nodes).symm

end BoundaryResearch

open GXMSS.IntervalMerkle OracleComp OracleSpec PRFScheme

namespace ExecutableGXMSSProbe
def frontierDigests (I : Interval h) (H : Type) [SampleableType H] : ProbComp (Fillers I H) :=
  let e := BoundaryResearch.equiv I
  (fun f n => f (e n)) <$> Fin.mOfFn (BoundaryResearch.nodes I).length (fun _ => ($ᵗ H : ProbComp H))

def frontierQueries {PP M H R Response : Type} (I : Interval h)
    (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) (pp : PP) :
    OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
      (Fillers I H) :=
  responseQueriesOfEquiv (BoundaryResearch.equiv I) p.fillerDigest
    (fun node : Subtree.FrontierNode I => .filler pp node.val.1 node.val.2)

theorem samplerLaw (I : Interval h) (H : Type) [SampleableType H] :
    frontierDigests I H =ᵈ sampleFillers I H := by
  let : MeasurableSpace H := ⊤
  apply EvalDistEq.of_evalDist_eq
  change 𝒟[Equiv.arrowCongr (BoundaryResearch.equiv I).symm (Equiv.refl H) <$>
    Fin.mOfFn _ (fun _ => ($ᵗ H : ProbComp H))] = 𝒟[Fintype.mPi (fun _ : Subtree.FrontierNode I => ($ᵗ H : ProbComp H))]
  rw [evalDist_mPi]
  exact evalDist_map_arrowCongr_mOfFn (BoundaryResearch.equiv I).symm (fun _ => ($ᵗ H : ProbComp H))

theorem realPrograms (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
    (I : Interval h) (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) (key : Key) (pp : PP) :
    simulateQ (prf.prfRealQueryImpl key) (frontierQueries I p pp) =
      simulateQ (prf.prfRealQueryImpl key) (GXMSS.Interval.PRFDerived.Unforgeability.fillerQueries I p pp) := by
  rw [GXMSS.Interval.PRFDerived.Unforgeability.fillerQueries_real, frontierQueries,
    simulateQ_prfRealQueryImpl_responseQueriesOfEquiv]
  rfl

theorem idealPrograms [DecidableEq (GXMSS.Interval.PRFDerived.Query PP M h v)]
    [SampleableType Response] [Countable H]
    (I : Interval h) (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) (pp : PP)
    (cache : (GXMSS.Interval.PRFDerived.Query PP M h v →ₒ Response).QueryCache)
    (hfresh : ∀ n : Subtree.FrontierNode I, cache (.filler pp n.val.1 n.val.2) = none) :
    (simulateQ (PRFScheme.prfIdealQueryImpl (D := GXMSS.Interval.PRFDerived.Query PP M h v) (R := Response))
        (frontierQueries I p pp)).run' cache =ᵈ
      (simulateQ PRFScheme.prfIdealQueryImpl
        (GXMSS.Interval.PRFDerived.Unforgeability.fillerQueries I p pp)).run' cache := by
  let input := fun n : Subtree.FrontierNode I =>
    (GXMSS.Interval.PRFDerived.Query.filler pp n.val.1 n.val.2 : GXMSS.Interval.PRFDerived.Query PP M h v)
  have hi : Function.Injective input := by
    intro i j hij
    obtain ⟨_, hlevel, hindex⟩ := GXMSS.Interval.PRFDerived.Query.filler.inj hij
    exact Subtype.ext (Prod.ext hlevel hindex)
  exact (run'_simulateQ_prfIdealQueryImpl_responseQueriesOfEquiv_evalDistEq_mPi_of_fresh
    (BoundaryResearch.equiv I) p.fillerDigest input hi cache hfresh).trans
    (run'_simulateQ_prfIdealQueryImpl_responseQueriesOfEquiv_evalDistEq_mPi_of_fresh
      (Fintype.equivFin _) p.fillerDigest input hi cache hfresh).symm

theorem fullQueryProgram (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (pp : PP) :
    frontierQueries (M := M) (v := v) (Interval.full h) p pp = pure isEmptyElim := by
  have hlen : (BoundaryResearch.nodes (Interval.full h)).length = Fintype.card (Subtree.FrontierNode (Interval.full h)) := by
    simpa using (Fintype.card_congr (BoundaryResearch.equiv (Interval.full h))).symm
  have hquota : IsTotalQueryBound (frontierQueries (M := M) (v := v) (Interval.full h) p pp)
      (BoundaryResearch.nodes (Interval.full h)).length :=
    isTotalQueryBound_responseQueriesOfEquiv (BoundaryResearch.equiv (Interval.full h)) _ _
  rw [hlen, Fintype.card_of_isEmpty] at hquota
  obtain ⟨fillers, hf⟩ := isTotalQueryBound_zero_iff.mp hquota
  exact hf.trans (congrArg pure (Subsingleton.elim fillers _))

def interior : Interval 3 := ⟨2, 5, by decide⟩
def addresses (I : Interval h) : List (Nat × Nat) :=
  List.ofFn fun i : Fin (BoundaryResearch.nodes I).length =>
    let p := ((BoundaryResearch.equiv I).symm i).val
    (p.1.val, p.2.val)
end ExecutableGXMSSProbe


namespace GXMSS.Interval

open GXMSS.IntervalMerkle IncomparableEncoding

variable {PP T X H M R : Type} {h w v : ℕ}

def trialKeygen [SampleableType H] (hash : HashInstance PP T X H h w v)
    (I : Interval h) : ProbComp (GXMSS.PublicKey PP H × SecretKey PP H h v I) := do
  let pp ← (HashInstance.thf hash).seedGen
  let starts ← GXMSS.sampleStarts H h v
  let fillers ← ExecutableGXMSSProbe.frontierDigests I H
  pure (keys hash I pp starts fillers)

def trialScheme [SampleableType H] [SampleableType R] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : Interval h) :
    SyncSignatureAlg ProbComp M (GXMSS.PublicKey PP H) (SecretKey PP H h v I)
      (GXMSS.Signature R H h v) (Fin (2 ^ h)) where
  keygen := trialKeygen hash I
  sign := sign hash enc K I
  verify := GXMSS.verify hash enc

end GXMSS.Interval

namespace GXMSS.Interval.Unforgeability

open GXMSS.IntervalMerkle GXMSS.Interval.MerkleWitnesses GXMSS.Interval GXMSS.Interval.Filler
open SyncSignatureAlg OracleSpec OracleComp TweakableHash

variable {PP T X H M R : Type} {h w v : ℕ}
  [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M]
  [DecidableEq (GXMSS.Signature R H h v)]
  (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
  (K : ℕ) (I : Interval h)

def trialActiveMatchingEvent (sk : SecretKey PP H h v I)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    Bool :=
  let (_, (e, msg, sig), _) := out
  strongValid (trialScheme P enc K I) out &&
    match enc.encode sk.complete.seed msg sig.randomizer e with
    | none => false
    | some word =>
      decide (Epoch.IsActive I e ∧
        (sk.complete.endpoints e,
          authPath P I sk.complete.seed sk.complete.endpoints sk.fillers e) =
        (fun i => P.chain sk.complete.seed e i (word i) (2 ^ w - 1 - (word i).val) (sig.ots i),
          sig.path))

end GXMSS.Interval.Unforgeability

namespace GXMSS.Interval.Unforgeability

open OracleComp OracleSpec TweakableHash GXMSS.IntervalMerkle GXMSS.Reductions SyncSignatureAlg

variable {PP T X H M R : Type} {h w v : ℕ}

def trialTcrIntervalSetup [SampleableType H]
    (P : HashInstance PP T X H h w v) (I : Interval h) (capacity : ℕ) :
    OracleComp (unifSpec + (SM_DT_TCR_challengeSpec T X H +
      collectionSpec (SM_DT_TCR_Problem.standalone P.thf capacity).thColl))
      (IntervalTCRState H h v I) := do
  let starts ← OracleComp.liftComp (GXMSS.sampleStarts H h v) _
  let fillers ← OracleComp.liftComp (ExecutableGXMSSProbe.frontierDigests I H) _
  let key ← SM_DT_TCR_registerProgram (.standalone P.thf capacity) (keyProgram P I starts fillers)
  return ⟨starts, fillers, key⟩

def trialMerkleTargetCollisionAdversaryAtCapacity [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : Interval h)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (capacity : ℕ) :
    SM_DT_TCR_Adversary (.standalone P.thf capacity) where
  State := IntervalTCRState H h v I
  choose := trialTcrIntervalSetup P I capacity
  forge state pp :=
    match state.key with
    | none => pure (0, P.vectorInput (state.starts 0))
    | some (endpoints, root) => do
      let pk : GXMSS.PublicKey PP H := ⟨root, pp⟩
      let sk : GXMSS.Interval.SecretKey PP H h v I :=
        ⟨⟨pp, state.starts, endpoints⟩, state.fillers⟩
      let out ← (trialScheme P enc K I).interactionWithKeys A pk sk
      return intervalMerkleCandidate P enc I pp state.starts endpoints state.fillers out

def trialMerkleTargetCollisionAdversary [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : Interval h)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : SM_DT_TCR_Adversary (merkleTcrProblem P) :=
  trialMerkleTargetCollisionAdversaryAtCapacity P enc K I A (merkleTcrProblem P).numTargets

end GXMSS.Interval.Unforgeability

namespace GXMSS.Interval.Reductions.Chain
open IncomparableEncoding ENNReal OracleComp OracleSpec TweakableHash
  GXMSS.Reductions GXMSS.Interval.Reductions GXMSS.IntervalMerkle SyncSignatureAlg
variable {PP T X H M R : Type} {h w v : ℕ}

def trialChainSetup [SampleableType H]
    (P : HashInstance PP T X H h w v) (I : Interval h) :
    OracleComp (unifSpec + (SM_DT_TCR_challengeSpec T X H +
      collectionSpec (chainTCRProblem P).thColl)) (ChainState T X H h v I) := do
  let fallback ← liftComp ($ᵗ H) _
  let starts ← liftComp (GXMSS.sampleStarts H h v) _
  let (ys, targets) ← (simulateQ (registerStep P (chainTCRProblem P).numTargets fallback)
    (endpointsProgram P starts)).run []
  let fillers ← liftComp (ExecutableGXMSSProbe.frontierDigests I H) _
  return ⟨starts, ys, targets, fallback, fillers⟩

def trialChainCollisionReduction
    [SampleableType H] [SampleableType R] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ) (I : Interval h)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v))
    (candidate : List (T × X) → H → PP → ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v) → ℕ × X) :
    SM_DT_TCR_Adversary (chainTCRProblem P) where
  State := ChainState T X H h v I
  choose := trialChainSetup P I
  forge st pp := do
    let sk : GXMSS.Interval.SecretKey PP H h v I := ⟨⟨pp, st.starts, st.endpoints⟩, st.fillers⟩
    let pk : GXMSS.PublicKey PP H := ⟨root P I pp st.endpoints st.fillers, pp⟩
    let out ← (trialScheme P enc K I).interactionWithKeys A pk sk
    return candidate st.targets st.fallback pp out

def trialSameMessageRandomizerChainTargetCollisionReduction
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ) (I : Interval h)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : SM_DT_TCR_Adversary (chainTCRProblem P) :=
  trialChainCollisionReduction P enc K I A (firstChainCandidate P enc)

def trialChainCutTargetCollisionReduction [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ) (I : Interval h)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : SM_DT_TCR_Adversary (chainTCRProblem P) :=
  trialChainCollisionReduction P enc K I A (secondChainCandidate P enc)

end GXMSS.Interval.Reductions.Chain

namespace GXMSS.Interval.Reductions
open OracleComp OracleSpec IncomparableEncoding GXMSS.Reductions GXMSS.IntervalMerkle
    SyncSignatureAlg
variable {PP T X H M R : Type} {h w v : ℕ}

def trialIntervalChainRemainderObservation
    [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ) (I : Interval h)
    (fillers : Fillers I H) (out : ChainSpliceResult PP H M R h v) : Bool :=
  let pk := out.pk
  let (epoch, message, signature) := out.forgery
  let history := out.history
  let view : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v) := (pk, out.forgery, history)
  let sk := out.sk
  let endpoints := sk.endpoints
  -- The matching gate observes seed/endpoints only; its start field is irrelevant.
  let observedKey : GXMSS.Interval.SecretKey PP H h v I :=
    ⟨⟨pk.seed, endpoints, endpoints⟩, fillers⟩
  GXMSS.Interval.Unforgeability.trialActiveMatchingEvent P enc K I observedKey view &&
    !intervalEncodingCollision enc I view &&
    (match history epoch with
    | some (first, some honest) => decide ((first, honest.randomizer) ≠
        (message, signature.randomizer) ∨ honest.ots = signature.ots)
    | _ => true) && designatedCutHolds P enc out

def trialIntervalSelectedCut
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (selector : Guess h w v)
    (out : ChainSpliceResult PP H M R h v) : Bool :=
  let pk := out.pk
  let (epoch, message, signature) := out.forgery
  match out.history epoch with
  | some (first, some honest) =>
    match enc.encode pk.seed first honest.randomizer epoch,
        enc.encode pk.seed message signature.randomizer epoch with
    | some honestWord, some forgedWord =>
      match IncomparableEncoding.findLt forgedWord honestWord with
      | none => false
      | some i => decide (selector.epoch = epoch ∧ selector.chain = i ∧
          (selector.position).val + 1 = (honestWord i).val)
    | _, _ => false
  | _ =>
    match enc.encode pk.seed message signature.randomizer epoch with
    | none => false
    | some word =>
      match IncomparableEncoding.findNonMaximum word with
      | none => false
      | some i => decide (selector.epoch = epoch ∧ selector.chain = i ∧
          (selector.position).val + 1 = 2 ^ w - 1)

def trialIntervalSelectedChainObservation
    [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ) (I : Interval h)
    (fillers : Fillers I H) (selector : Guess h w v)
    (out : ChainSpliceResult PP H M R h v) : Bool :=
  trialIntervalChainRemainderObservation P enc K I fillers out && trialIntervalSelectedCut enc selector out

end GXMSS.Interval.Reductions

namespace GXMSS.Interval.Reductions.Chain
open OracleComp OracleSpec TweakableHash IncomparableEncoding GXMSS.IntervalMerkle
    GXMSS.Reductions GXMSS.Interval.Reductions SyncSignatureAlg
variable {PP T X H M R : Type} {h w v : ℕ}

def trialExtractChainPreimageWithFallback
    [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ) (I : Interval h)
    (fillers : Fillers I H) (guess : Guess h w v) (fallback : H)
    (out : ChainSpliceResult PP H M R h v) : H :=
  let pk := out.pk
  if trialIntervalSelectedChainObservation P enc K I fillers guess out = false then fallback
  else
    let (epoch, message, signature) := out.forgery
    match out.history epoch with
    | some (first, some honest) =>
      match enc.encode pk.seed first honest.randomizer epoch,
          enc.encode pk.seed message signature.randomizer epoch with
      | some honestWord, some forgedWord =>
        match IncomparableEncoding.findLt forgedWord honestWord with
        | none => fallback
        | some i =>
          match P.findChainCut pk.seed epoch i (forgedWord i) (honestWord i)
              (2 ^ w - 1) (honest.ots i) (signature.ots i) with
          | some (.inl preimage) => preimage
          | _ => fallback
      | _, _ => fallback
    | _ =>
      match enc.encode pk.seed message signature.randomizer epoch with
      | none => fallback
      | some word =>
        match IncomparableEncoding.findNonMaximum word with
        | none => fallback
        | some i => P.chain pk.seed epoch i (word i)
            (2 ^ w - 2 - (word i).val) (signature.ots i)

def trialChainPREPick
    [SampleableType H] [NeZero v] [NeZero (2 ^ w - 1)]
    (P : HashInstance PP T X H h w v) (I : Interval h) :
    OracleComp (unifSpec + (SM_DT_PRE_challengeSpec T H +
      collectionSpec (chainPREProblem P).thColl)) (ChainPREState H h w v I) := by
  letI : NeZero (I.last.val - I.first.val + 1) := ⟨by omega⟩
  exact do
    let selector ← OracleComp.liftComp ($ᵗ (ActiveSelector I w v)) _
    let starts ← OracleComp.liftComp (GXMSS.sampleStarts H h v) _
    let fillers ← OracleComp.liftComp (ExecutableGXMSSProbe.frontierDigests I H) _
    let guess := activeGuess I selector
    let answer ← liftM ((unifSpec + (SM_DT_PRE_challengeSpec T H +
      collectionSpec (chainPREProblem P).thColl)).query (.inr (.inl
        (P.chainTweak (guess.epoch, guess.chain, guess.position)))))
    return ⟨selector, answer, starts, fillers⟩

end GXMSS.Interval.Reductions.Chain

namespace GXMSS.Interval.Reductions.Chain
open IncomparableEncoding ENNReal OracleComp OracleSpec TweakableHash
  GXMSS.Reductions GXMSS.Interval.Reductions GXMSS.IntervalMerkle SyncSignatureAlg
variable {PP T X H M R : Type} {h w v : ℕ}

def trialChainPreimageReduction
    [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ) (I : Interval h)
    (hv : 0 < v) (hw : 0 < w)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    SM_DT_PRE_Adversary (chainPREProblem P) := by
  letI : NeZero v := ⟨Nat.ne_of_gt hv⟩
  letI : NeZero (2 ^ w - 1) := ⟨by
    have := Nat.one_lt_two_pow (by omega : w ≠ 0)
    omega⟩
  exact {
    State := ChainPREState H h w v I
    choose := trialChainPREPick P I
    invert state pp := do
      let guess := activeGuess I state.selector
      let starts := state.starts
      let fallback := starts 0 0
      match state.answer with
      | none => return (0, fallback)
      | some response =>
        let out ← runContextSpliced P enc K (intervalChainContext P I state.fillers)
          A pp guess response state.starts
        let preimage := trialExtractChainPreimageWithFallback P enc K I state.fillers guess fallback out
        return (0, preimage) }

end GXMSS.Interval.Reductions.Chain

namespace GXMSS.Interval.PRFDerived.Unforgeability
open OracleComp OracleSpec IncomparableEncoding ENNReal GXMSS GXMSS.IntervalMerkle
open ProbabilityTheory MeasureTheory PRFScheme
variable {Key PP T X H M R Response : Type} {h w v : ℕ}

def trialKeyMaterialQueries (I : Interval h)
    (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) :
    OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
      (PP × (Fin (2 ^ h) → Fin v → H) × Fillers I H) := do
  let pp ← publicSeedQuery p
  let starts ← startQueries I p pp
  let fillers ← ExecutableGXMSSProbe.frontierQueries I p pp
  pure (pp, starts, fillers)

end GXMSS.Interval.PRFDerived.Unforgeability

namespace GXMSS.Interval.PRFDerived.Unforgeability
open OracleComp OracleSpec IncomparableEncoding ENNReal GXMSS GXMSS.IntervalMerkle
open ProbabilityTheory MeasureTheory
open PRFScheme
variable {Key PP T X H M R Response : Type} {h w v : ℕ}

def trialOracleScheme [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (budget : ℕ) (I : Interval h) :
    SyncSignatureAlg
      (OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v) Response))
      M (PublicKey PP H) (GXMSS.Interval.SecretKey PP H h v I)
        (Signature R H h v) (Fin (2 ^ h)) where
  keygen := (fun material => GXMSS.Interval.keys hash I material.1 material.2.1 material.2.2) <$>
    trialKeyMaterialQueries I projection
  sign := oracleSign hash enc projection budget I
  verify := GXMSS.verify hash enc

def trialOracleInteraction [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (budget : ℕ) (I : Interval h)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
      (SyncSignatureAlg.ExperimentResult
        (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) := do
  let keys ← (trialOracleScheme hash enc projection budget I).keygen
  let outcome ← (simulateQ (SyncSignatureAlg.PRFSimulation.signingHandler
    (trialOracleScheme hash enc projection budget I) keys.2) (adv.forge keys.1)).run
      SyncSignatureAlg.emptyHistory
  pure (keys.1, outcome.1, outcome.2)

def trialPrfReduction [DecidableEq H] [DecidableEq M]
    [DecidableEq (Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (budget : ℕ) (I : Interval h)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    PRFScheme.PRFAdversary (GXMSS.Interval.PRFDerived.Query PP M h v) Response :=
  ((trialOracleScheme hash enc projection budget I).strongValid <$>
    trialOracleInteraction hash enc projection budget I adv :
      OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
        Bool)

end GXMSS.Interval.PRFDerived.Unforgeability

namespace GXMSS.PRFDerived.Unforgeability
open OracleComp OracleSpec GXMSS GXMSS.IntervalMerkle
open PRFScheme.DomainTransport
variable {Key PP T X H M R Response : Type} {h w v : ℕ}

def trialAdaptiveInteraction [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation PP H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :=
  simulateQ (inputMap projectQuery)
    (GXMSS.Interval.PRFDerived.Unforgeability.trialOracleInteraction hash enc
      (intervalProjection p) budget (Interval.full h) adv)

def trialRandgenPRFReduction [DecidableEq H] [DecidableEq M]
    [DecidableEq (Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation PP H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    PRFScheme.PRFAdversary (GXMSS.PRFDerived.Query PP M h v) Response :=
  let run := trialAdaptiveInteraction hash enc p budget adv
  ((SyncSignatureAlg.strongValid
    (GXMSS.Interval.PRFDerived.Unforgeability.trialOracleScheme hash enc
      (intervalProjection p) budget (Interval.full h))) <$> run :
      OracleComp (PRFScheme.PRFOracleSpec (GXMSS.PRFDerived.Query PP M h v) Response) Bool)

end GXMSS.PRFDerived.Unforgeability

namespace ExecutableGXMSSProbe
open GXMSS GXMSS.IntervalMerkle GXMSS.Interval.Unforgeability GXMSS.Interval.Reductions.Chain
open GXMSS.Reductions SyncSignatureAlg OracleComp OracleSpec GXMSS.Interval.Reductions

private theorem emptySampler {ι H : Type} [IsEmpty ι] [SampleableType H]
    {n : ℕ} (e : ι ≃ Fin n) :
    (fun (t : Fin n → H) i => t (e i)) <$> Fin.mOfFn n (fun _ => ($ᵗ H : ProbComp H)) =
      pure (isEmptyElim : ι → H) := by
  cases n with
  | zero =>
    rw [Fin.mOfFn_zero, map_pure]
    exact congrArg pure (Subsingleton.elim _ _)
  | succ n => exact isEmptyElim (e.symm 0)

theorem fullSampler (h : Nat) (H : Type) [SampleableType H] :
    frontierDigests (Interval.full h) H = pure isEmptyElim := emptySampler _

variable {PP T X H M R Response : Type} {h w v : ℕ}
    [SampleableType H] [SampleableType R] [DecidableEq T] [DecidableEq X] [DecidableEq H]
    [DecidableEq M] [DecidableEq R] [DecidableEq (Signature R H h v)]
    (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (K : ℕ) (hv : 0 < v) (hw : 0 < w)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (p : GXMSS.PRFDerived.Interpretation PP H R Response)

omit [DecidableEq M] [DecidableEq R] [DecidableEq (Signature R H h v)] in
theorem fullMerkle :
    trialMerkleTargetCollisionAdversary P enc K (Interval.full h) A =
    merkleTargetCollisionAdversary P enc K (Interval.full h) A := by
  simp only [trialMerkleTargetCollisionAdversary, merkleTargetCollisionAdversary,
    trialMerkleTargetCollisionAdversaryAtCapacity, merkleTargetCollisionAdversaryAtCapacity,
    trialTcrIntervalSetup, tcrIntervalSetup, GXMSS.Interval.trialScheme, GXMSS.Interval.scheme,
    GXMSS.Interval.trialKeygen, GXMSS.Interval.keygen, fullSampler, sampleFillers_full]
  rfl

omit [DecidableEq M] [DecidableEq R] [DecidableEq (Signature R H h v)] in
theorem fullChainOne :
    trialSameMessageRandomizerChainTargetCollisionReduction P enc K (Interval.full h) A =
    sameMessageRandomizerChainTargetCollisionReduction P enc K (Interval.full h) A := by
  simp only [trialSameMessageRandomizerChainTargetCollisionReduction, sameMessageRandomizerChainTargetCollisionReduction,
    trialChainCollisionReduction, chainCollisionReduction, trialChainSetup, chainSetup,
    GXMSS.Interval.trialScheme, GXMSS.Interval.scheme, GXMSS.Interval.trialKeygen, GXMSS.Interval.keygen,
    fullSampler, sampleFillers_full]

omit [DecidableEq M] [DecidableEq R] [DecidableEq (Signature R H h v)] in
theorem fullChainTwo :
    trialChainCutTargetCollisionReduction P enc K (Interval.full h) A =
    chainCutTargetCollisionReduction P enc K (Interval.full h) A := by
  simp only [trialChainCutTargetCollisionReduction, chainCutTargetCollisionReduction,
    trialChainCollisionReduction, chainCollisionReduction, trialChainSetup, chainSetup,
    GXMSS.Interval.trialScheme, GXMSS.Interval.scheme, GXMSS.Interval.trialKeygen, GXMSS.Interval.keygen,
    fullSampler, sampleFillers_full]

omit [DecidableEq T] [DecidableEq X] in
theorem fullPRE :
    trialChainPreimageReduction P enc K (Interval.full h) hv hw A =
    chainPreimageReduction P enc K (Interval.full h) hv hw A := by
  simp only [trialChainPreimageReduction, chainPreimageReduction, trialChainPREPick, chainPREPick,
    trialExtractChainPreimageWithFallback, extractChainPreimageWithFallback,
    trialIntervalSelectedChainObservation, intervalSelectedChainObservation, trialIntervalSelectedCut,
    intervalSelectedCut, trialIntervalChainRemainderObservation, intervalChainRemainderObservation,
    trialActiveMatchingEvent, activeMatchingEvent, GXMSS.Interval.trialScheme, GXMSS.Interval.scheme,
    GXMSS.Interval.trialKeygen, GXMSS.Interval.keygen, fullSampler, sampleFillers_full]
  rfl

omit [SampleableType H] [SampleableType R] [DecidableEq T] [DecidableEq X] [DecidableEq R] in
theorem fullPRF :
    GXMSS.PRFDerived.Unforgeability.trialRandgenPRFReduction P enc p K A =
    GXMSS.PRFDerived.Unforgeability.randgenPRFReduction P enc p K A := by
  open GXMSS.PRFDerived.Unforgeability GXMSS.Interval.PRFDerived.Unforgeability in
    simp only [trialRandgenPRFReduction, randgenPRFReduction, trialAdaptiveInteraction, adaptiveInteraction,
      trialOracleScheme, oracleScheme, trialOracleInteraction, oracleInteraction,
      trialKeyMaterialQueries, keyMaterialQueries, fullQueryProgram, fillerQueries_full]
end ExecutableGXMSSProbe
