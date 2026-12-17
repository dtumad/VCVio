/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# North star, tier 7: interactive protocols

Steps of completeness and soundness proofs for interactive protocols run against a shared oracle,
in the form they take in ArkLib. A protocol there is an `OptionT` program over the sum of a shared
oracle and the verifier's challenges. It runs under `impl + QueryImpl.liftTarget (StateT σ
ProbComp) ch` from an initial state drawn by `init`, and the output is kept:
`OptionT.mk ((·.1) <$> (simulateQ _ oa.run).run s)`. A paper reads these steps off the protocol:
an honest run that always accepts does so with probability one, a run that always rejects has no
mass, challenges are answered by the challenge sampler, and a bound for every challenge bounds the
average over a uniform one.
-/

public section

set_option experimental.vcgen true

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.NorthStar.Protocol

/-! ## Completeness -/

/- gap(pvcgen, 2026-12-07): an honest run that returns an accepted value on every path accepts with
probability one, from any sampled state and under any handler. Missing: reducing a probability-one
event of `OptionT.mk` to the support through the simulation
(`OptionT.prEvent_mk_simulateQ_run'_eq_one_of_support`). -/
example {ι σ α : Type} {spec : OracleSpec ι} (init : ProbComp σ)
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec (Option α)) (p : α → Prop)
    (h : ∀ o ∈ support oa, ∃ a, o = some a ∧ p a) :
    Pr{let a ← OptionT.mk (do let s ← init; (simulateQ impl oa).run' s)}[p a] = 1 := by
  fail_if_success (pvcgen; done)
  exact OptionT.prEvent_mk_simulateQ_run'_eq_one_of_support init impl oa p h

/- gap(pvcgen, 2026-12-07): the same in ArkLib's form, with the challenges answered by `ch` and the
initial state drawn inside `OptionT`. Missing: as above, and merging `liftM init` and the
`OptionT.mk` after it into one `OptionT.mk`. -/
example {ι ιc σ α : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (init : ProbComp σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oa : OptionT (OracleComp (oSpec + chSpec)) α) (p : α → Prop)
    (h : ∀ o ∈ support oa.run, ∃ a, o = some a ∧ p a) :
    1 ≤ Pr{let s ← liftM init; let z ← OptionT.mk ((fun x : Option α × σ ↦ x.1) <$>
        (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) oa.run).run s)}[p z] := by
  fail_if_success (pvcgen; done)
  refine le_of_eq (Eq.symm ?_)
  convert OptionT.prEvent_mk_simulateQ_run'_eq_one_of_support init
    (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) oa.run p h using 2
  apply OptionT.ext
  simp [StateT.run']
  rfl

/- gap(pvcgen, 2026-12-07): a two-stage protocol is complete when each stage is, as for a sequential
composition. Missing: the same reduction through simulation. The next example proves the
support claim for the bind. -/
example {ι ιc σ α β : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (init : ProbComp σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (ob : OptionT (OracleComp (oSpec + chSpec)) β)
    (oc : β → OptionT (OracleComp (oSpec + chSpec)) α)
    (q : β → Prop) (p : α → Prop)
    (hb : ∀ o ∈ support ob.run, ∃ b, o = some b ∧ q b)
    (hc : ∀ b, q b → ∀ o ∈ support (oc b).run, ∃ a, o = some a ∧ p a) :
    1 ≤ Pr{let s ← liftM init; let z ← OptionT.mk ((fun x : Option α × σ ↦ x.1) <$>
        (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch)
          (ob >>= oc).run).run s)}[p z] := by
  fail_if_success (pvcgen; done)
  have hs : ∀ o ∈ support (ob >>= oc).run, ∃ a, o = some a ∧ p a := by
    pvcgen +errorOnMissingSpec
    all_goals grind
  refine le_of_eq (Eq.symm ?_)
  convert OptionT.prEvent_mk_simulateQ_run'_eq_one_of_support init
    (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) (ob >>= oc).run p hs using 2
  apply OptionT.ext
  simp [StateT.run']
  rfl

/- Split the first stage of the bind and resume on the successful branch. -/
example {ι α β : Type} {spec : OracleSpec ι}
    (ob : OptionT (OracleComp spec) β) (oc : β → OptionT (OracleComp spec) α)
    (q : β → Prop) (p : α → Prop)
    (hb : ∀ o ∈ support ob.run, ∃ b, o = some b ∧ q b)
    (hc : ∀ b, q b → ∀ o ∈ support (oc b).run, ∃ a, o = some a ∧ p a) :
    ∀ o ∈ support (ob >>= oc).run, ∃ a, o = some a ∧ p a := by
  rw [MonadAttach.forall_support_iff_wp]
  open scoped Std.WP MonadAttach.DemonicSpec MonadAttach.DemonicWP in
    vcgen +jp
  all_goals grind

/-! ## Rejection and mass -/

/- gap(pvcgen, 2026-12-07): a run that always rejects has no mass. Missing:
`OptionT.prEvent_mk_eq_zero_iff` and `support_simulateQ_run'_subset`. -/
example {ι ιc σ α : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oa : OptionT (OracleComp (oSpec + chSpec)) α)
    (h : ∀ o ∈ support oa.run, o = none) :
    Pr{let _ ← OptionT.mk ((fun x ↦ x.1) <$>
        (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) oa.run).run s)}[True] =
      0 := by
  fail_if_success pvcgen
  rw [OptionT.prEvent_mk_eq_zero_iff]
  intro x hx _
  have hx' : some x ∈ support
      ((simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) oa.run).run' s) := hx
  exact absurd (h _ (support_simulateQ_run'_subset _ _ _ hx')) (by simp)

/- gap(pvcgen, 2026-12-07): a run that never rejects has mass one. Missing:
`OptionT.prEvent_mk_eq_one_iff` and `support_simulateQ_run'_subset`. -/
example {ι ιc σ α : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oa : OptionT (OracleComp (oSpec + chSpec)) α)
    (h : ∀ o ∈ support oa.run, o.isSome) :
    Pr{let _ ← OptionT.mk ((fun x ↦ x.1) <$>
        (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) oa.run).run s)}[True] =
      1 := by
  fail_if_success (pvcgen; done)
  rw [OptionT.prEvent_mk_eq_one_iff]
  intro o ho
  have ho' : o ∈ support
      ((simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) oa.run).run' s) := ho
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp (h o (support_simulateQ_run'_subset _ _ _ ho'))
  exact ⟨a, rfl, trivial⟩

/-! ## Runs of lifted programs

A computation over one summand, lifted into the sum of the shared oracle and the challenges. -/

/-- A program over the shared oracle, lifted into the sum, runs as under `impl` alone. -/
example {ι ιc σ β : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oa : OracleComp oSpec β) (p : β × σ → Prop) :
    Pr{let z ← (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch)
        (liftM oa : OracleComp (oSpec + chSpec) β)).run s}[p z] =
      Pr{let z ← (simulateQ impl oa).run s}[p z] := by
  simp [pvcgen_simp]

/-- A program over the challenges runs under `ch`, and the state is unchanged. -/
example {ι ιc σ β : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oc : OracleComp chSpec β) (p : β × σ → Prop) :
    Pr{let z ← (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch)
        (liftM oc : OracleComp (oSpec + chSpec) β)).run s}[p z] =
      Pr{let c ← simulateQ ch oc}[p (c, s)] := by
  simp [pvcgen_simp]

/-- A single challenge query is answered by `ch`, and the state is unchanged. -/
example {ι ιc σ : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (t : ιc) (p : chSpec.Range t × σ → Prop) :
    Pr{let z ← (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch)
        (query (spec := oSpec + chSpec) (Sum.inr t))).run s}[p z] =
      Pr{let u ← ch t}[p (u, s)] := by
  simp

/-- A round: a prover's computation over the shared oracle, then a challenge. -/
example {ι ιc σ β γ : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oa : OracleComp oSpec β) (oc : β → OracleComp chSpec γ) (p : (β × γ) × σ → Prop) :
    Pr{let z ← (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch)
        (do let b ← (liftM oa : OracleComp (oSpec + chSpec) β)
            let c ← (liftM (oc b) : OracleComp (oSpec + chSpec) γ)
            pure (b, c))).run s}[p z] =
      Pr{let z ← (simulateQ impl oa).run s; let c ← simulateQ ch (oc z.1)}[p ((z.1, c), z.2)] := by
  simp [pvcgen_simp]

/-- The first example with `liftComp` in place of `liftM`. -/
example {ι ιc σ β : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oa : OracleComp oSpec β) (p : β × σ → Prop) :
    Pr{let z ← (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch)
        (liftComp oa (oSpec + chSpec))).run s}[p z] =
      Pr{let z ← (simulateQ impl oa).run s}[p z] := by
  grind

/-! ## Soundness and averages -/

/-- A bound on the event after every output of a prefix bounds the event of the whole run. -/
example {ι α β : Type} {spec : OracleSpec ι} (H : QueryImpl spec ProbComp)
    (pre : OracleComp spec β) (k : β → OracleComp spec α) (ev : α → Prop) (ε : ℝ≥0∞)
    (h : ∀ b, Pr{let x ← simulateQ H (k b)}[ev x] ≤ ε) :
    Pr{let b ← simulateQ H pre; let x ← simulateQ H (k b)}[ev x] ≤ ε := by
  rw [← map_bind]
  exact prEvent_bind_le_of_forall_le _ _ _ h

/-- A bound for every challenge bounds the average over a uniform challenge. -/
example {α β : Type} [SampleableType α] (f : α → ProbComp β) (q : β → Prop) (ε : ℝ≥0∞)
    (h : ∀ a, Pr{let x ← f a}[q x] ≤ ε) :
    Pr{let a ← $ᵗ α; let x ← f a}[q x] ≤ ε := by
  rw [← map_bind]
  exact prEvent_bind_le_of_forall_le _ _ _ h

/- gap(pvcgen, 2026-12-07): an event of an `OptionT` program has positive probability exactly when
some possible present value satisfies it. Missing: `OptionT.prEvent_mk_pos_iff`. -/
example {α : Type} (mx : OptionT ProbComp α) (p : α → Prop) :
    0 < Pr{let x ← mx}[p x] ↔ ∃ x ∈ support mx, p x := by
  fail_if_success pvcgen
  exact OptionT.prEvent_mk_pos_iff mx.run p

end VCVioTest.ProgramLogic.NorthStar.Protocol
