/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import CslibFrontier.Computability.Probabilistic.OracleSimulation
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The replay fork of a word program, at the machine

A replay fork runs a program once, selects one of its requests, and runs it again with the same
replies before that request and fresh replies from it on. When every source of randomness of the
program is a request, as for programs over an interface that includes its coins, the second run
is the program itself against a handler that answers from a record of the first.

This module states that fork for a program over cslib-frontier's word oracle interface and proves
it strict PPT for every oracle PPT program (`isPPTOn_wordFork`). Both runs are one run of the
program against `replayHandler`: it answers the `n`-th request from a list of replies while the list
lasts and from a sampler after, and logs each request with its reply. The certificate is
cslib-frontier's stateful substitution law, `IsOraclePPTOn.run_interpret_preprocess`, with no
machine built for the fork.
-/

@[expose] public section

namespace VCVioFrontier.ReplayFork

open Cslib Cslib.Probability Turing.MultiTapeTM

variable {Op α β : Type}

/-- A logged request and its reply. -/
abbrev Entry (Op : Type) := (Op × List Bool) × List Bool

/-- Answer the `n`-th request, `n` the length of the log, from `replies` while it lasts and from
`sample` after, and log the request with its reply. -/
def replayHandler (sample : Op × List Bool → ProbComp (List Bool)) (replies : List (List Bool))
    (request : Op × List Bool) (log : List (Entry Op)) : ProbComp (List Bool × List (Entry Op)) :=
  if log.length < replies.length then
    pure (replies.getD log.length [], log ++ [(request, replies.getD log.length [])])
  else
    (fun reply => (reply, log ++ [(request, reply)])) <$> sample request

/-- Run `program` on its input against `replayHandler`, from the empty log. Its own coins are
drawn freshly. -/
def replayRun (program : α → WordOracleComp Op β) (sample : Op × List Bool → ProbComp (List Bool))
    (x : α × List (List Bool)) : ProbComp (β × List (Entry Op)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n)) (replayHandler sample x.2))
      (program x.1)).run []

/-- The position `select` names after a run that returned `first`, or `0` when it names none. -/
def forkIndex (select : α × β × List (Entry Op) → Option ℕ) (a : α)
    (first : β × List (Entry Op)) : ℕ :=
  (select (a, first.1, first.2)).getD 0

/-- Whether `select` names a position inside the log of the run that returned `first`. -/
def forks (select : α × β × List (Entry Op) → Option ℕ) (a : α)
    (first : β × List (Entry Op)) : Bool :=
  (select (a, first.1, first.2)).isSome && decide (forkIndex select a first < first.2.length)

/-- The second half of the fork after a first run that returned `first`. If `select` names a
position `k` of the log, draw a fresh reply to the `k`-th request. Unless it equals the logged
reply, run again with the logged replies before `k` and the fresh reply at `k`, and return both
outputs when `select` names `k` again. -/
def forkSecond [Inhabited Op] (program : α → WordOracleComp Op β)
    (sample : Op × List Bool → ProbComp (List Bool)) (select : α × β × List (Entry Op) → Option ℕ)
    (a : α) (first : β × List (Entry Op)) : ProbComp (Option (β × β)) :=
  if forks select a first then do
    let fresh ← sample (first.2.getD (forkIndex select a first) default).1
    if fresh = (first.2.getD (forkIndex select a first) default).2 then pure none
    else
      (fun second => if select (a, second.1, second.2) = some (forkIndex select a first) then
          some (first.1, second.1) else none) <$>
        replayRun program sample
          (a, (first.2.take (forkIndex select a first)).map Prod.snd ++ [fresh])
  else pure none

/-- **The replay fork of a word program.** Run `program` once with fresh replies, logging them,
then complete the fork with `forkSecond`. -/
def wordFork [Inhabited Op] (program : α → WordOracleComp Op β)
    (sample : Op × List Bool → ProbComp (List Bool)) (select : α × β × List (Entry Op) → Option ℕ)
    (a : α) : ProbComp (Option (β × β)) := do
  let first ← replayRun program sample (a, [])
  forkSecond program sample select a first

variable {source : α ↪ List Bool} {output : β ↪ List Bool} {opEnc : Op ↪ List Bool}

/-- The encoding of a log entry. -/
abbrev encEntry (opEnc : Op ↪ List Bool) : Entry Op ↪ List Bool :=
  encPair (encPair opEnc encBits) encBits

/-- The longest encoding of an operation. -/
def opMax [Fintype Op] (opEnc : Op ↪ List Bool) : ℕ := Finset.univ.sup fun op => (opEnc op).length

theorem length_opEnc_le [Fintype Op] (op : Op) : (opEnc op).length ≤ opMax opEnc :=
  Finset.le_sup (f := fun op => (opEnc op).length) (Finset.mem_univ op)

section Certificate

variable {program : α → WordOracleComp Op β}
  {sample : Op × List Bool → ProbComp (List Bool)} {replyBound : List Bool → ℕ}

theorem isPPTOn_replayHandler
    (hsample : IsPPTOn (encPair opEnc encBits) encBits sample) :
    IsPPTOn (encPair (encPair source (encList encBits))
        (encPair (encPair opEnc encBits) (encList (encEntry opEnc))))
      (encPair encBits (encList (encEntry opEnc)))
      (fun x => replayHandler sample x.1.2 x.2.1 x.2.2) := by
  unfold replayHandler
  apply IsPPTOn.ite
  · polytime
  · apply ComputableInPolyTime.isPPTOn
    polytime
  · refine IsPPTOn.map_with (hsample.preprocess
      (prepare := fun x : (α × List (List Bool)) × (Op × List Bool) × List (Entry Op) => x.2.1)
      (by polytime)) ?_
    polytime

/-- A reply read from a framed list is no longer than the list's encoding. -/
private theorem length_getD_le (replies : List (List Bool)) (n : ℕ) :
    (replies.getD n []).length ≤ (encList encBits replies).length := by
  induction replies generalizing n with
  | nil => simp
  | cons reply replies ih =>
      cases n with
      | zero => simp only [List.getD_cons_zero]; enc_len
      | succ n => simp only [List.getD_cons_succ]; have := ih n; enc_len

/-- **One replay run is strict PPT** for every oracle PPT program, given a strict PPT sampler
whose replies have polynomially bounded length. The run's input is the program's input and the
replies to replay. -/
theorem isPPTOn_replayRun [Finite Op] [DecidableEq Op]
    (hprogram : IsOraclePPTOn source output program)
    (hsample : IsPPTOn (encPair opEnc encBits) encBits sample)
    (hreplyBound : ComputableInPolyTime replyBound encBits encUnary)
    (hbound : ∀ request, ∀ reply ∈ (ProbComp.eval (sample request)).support,
      reply.length ≤ replyBound request.2) :
    IsPPTOn (encPair source (encList encBits)) (encPair output (encList (encEntry opEnc)))
      (replayRun program sample) := by
  have : Fintype Op := Fintype.ofFinite Op
  refine hprogram.run_interpret_preprocess (input := encPair source (encList encBits))
    (operationEncoding := opEnc) (stateEncoding := encList (encEntry opEnc))
    (handler := fun x request log => replayHandler sample x.2 request log)
    (prepare := Prod.fst) (initial := fun _ => [])
    (resources := fun x word => 8 * ((encPair source (encList encBits) x).length + word.length +
      replyBound word + opMax opEnc + 1))
    (by polytime) (isPPTOn_replayHandler hsample) (ComputableInPolyTime.const _)
    (fun _ _ => True) (fun _ => trivial) (by polytime) ?_
  intro x request log _ result hresult
  refine ⟨trivial, ?_⟩
  have hop := length_opEnc_le (opEnc := opEnc) request.1
  unfold replayHandler at hresult
  split_ifs at hresult with hlt
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
    subst hresult
    have hget := length_getD_le x.2 log.length
    have hx : (encList encBits x.2).length ≤ (encPair source (encList encBits) x).length := by
      enc_len
    constructor
    · dsimp only; omega
    · enc_len [encList_append]
  · simp only [ProbComp.eval_map, PMF.support_map, Set.mem_image] at hresult
    obtain ⟨reply, hreply, rfl⟩ := hresult
    have hr := hbound request reply hreply
    constructor
    · dsimp only; omega
    · enc_len [encList_append]

/-- **The replay fork is strict PPT** for every oracle PPT program, given a strict PPT sampler
whose replies have polynomially bounded length and a polynomial-time selector. -/
theorem isPPTOn_wordFork [Finite Op] [DecidableEq Op] [Inhabited Op]
    {select : α × β × List (Entry Op) → Option ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hsample : IsPPTOn (encPair opEnc encBits) encBits sample)
    (hreplyBound : ComputableInPolyTime replyBound encBits encUnary)
    (hbound : ∀ request, ∀ reply ∈ (ProbComp.eval (sample request)).support,
      reply.length ≤ replyBound request.2)
    (hselect : ComputableInPolyTime select
      (encPair source (encPair output (encList (encEntry opEnc)))) (encOption encUnary)) :
    IsPPTOn source (encOption (encPair output output)) (wordFork program sample select) := by
  have hrun := isPPTOn_replayRun hprogram hsample hreplyBound hbound
  let E := encPair source (encPair output (encList (encEntry opEnc)))
  have hk : ComputableInPolyTime (fun p : α × β × List (Entry Op) => forkIndex select p.1 p.2)
      E encUnary := by
    unfold forkIndex; polytime
  have hforks : ComputableInPolyTime (fun p : α × β × List (Entry Op) => forks select p.1 p.2)
      E encBool := by
    unfold forks; polytime
  have hentry : ComputableInPolyTime
      (fun p : α × β × List (Entry Op) => p.2.2.getD (forkIndex select p.1 p.2) default)
      E (encEntry opEnc) := by polytime
  have hsecond : IsPPTOn E (encOption (encPair output output))
      (fun p : α × β × List (Entry Op) => forkSecond program sample select p.1 p.2) := by
    unfold forkSecond
    refine IsPPTOn.cond hforks ?_ (ComputableInPolyTime.const _).isPPTOn
    refine IsPPTOn.bind_with (hsample.preprocess (by polytime)) ?_
    have hlogged : ComputableInPolyTime
        (fun q : (α × β × List (Entry Op)) × List Bool =>
          (q.1.2.2.getD (forkIndex select q.1.1 q.1.2) default).2) (encPair E encBits) encBits := by
      have := hentry.comp (ComputableInPolyTime.fst E encBits); polytime
    refine IsPPTOn.ite (ComputableInPolyTime.decide_eq' (encB := encBits) (by polytime) hlogged)
      (ComputableInPolyTime.const _).isPPTOn ?_
    refine IsPPTOn.map_with (hrun.preprocess (by polytime)) ?_
    polytime
  exact hrun.preprocess (prepare := fun a => (a, ([] : List (List Bool)))) (by polytime)
    |>.bind_with hsecond

end Certificate

end VCVioFrontier.ReplayFork
