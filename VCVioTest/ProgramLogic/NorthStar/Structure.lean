/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.Constructions.Replicate.Basic

/-!
# North star, tier 1: program structure

Probability-one facts that follow from the shape of a program alone: `pure`, `bind`, `map`,
`if`, `match`, `let`, loops with an invariant, and the `StateT`, `ReaderT` and `ExceptT` layers
over `ProbComp`. A paper never states these; it reads them off the code.
-/

public section

set_option experimental.vcgen true

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.NorthStar.Structure

/-! ## `pure`, `bind`, `map`, `if`, `match` and `let` -/

example (a : ℕ) : Pr{let x ← (pure a : ProbComp ℕ)}[x = a] = 1 := by
  open scoped OracleComp.Lower.Pointwise in
    pvcgen

example :
    Pr{let x ← (do let a ← pure 2; let b ← pure 3; pure (a + b) : ProbComp ℕ)}[x = 5] = 1 := by
  open scoped OracleComp.Lower.Pointwise in
    pvcgen

example : Pr{let x ← ((· + 1) <$> (pure 2 : ProbComp ℕ))}[x = 3] = 1 := by
  open scoped OracleComp.Lower.Pointwise in
    pvcgen

example (c : Bool) : Pr{let x ← (if c then pure 1 else pure 2 : ProbComp ℕ)}[0 < x] = 1 := by
  open scoped OracleComp.Lower.Pointwise in
    pvcgen

example (o : Option ℕ) :
    Pr{let x ← (match o with | some n => pure (n + 1) | none => pure 1 : ProbComp ℕ)}[0 < x] =
      1 := by
  open scoped OracleComp.Lower.Pointwise in
    pvcgen; simp [wp_norm, pvcgen_finish]

example : Pr{let x ← (do let k := 3; pure (k + 1) : ProbComp ℕ)}[x = 4] = 1 := by
  open scoped OracleComp.Lower.Pointwise in
    pvcgen

/-! ## Loops

`n` draws give a list of length `n`. A loop over `List.foldlM` takes its invariant as a function
of the prefix, the suffix and the state, and leaves the step's parity condition. -/

example (n : ℕ) : Pr{let xs ← ($ᵗ Bool).replicate n}[xs.length = n] = 1 := by
  open scoped OracleComp.Lower.Pointwise in
    pvcgen; simp [wp_norm, pvcgen_finish]
    grind

example (xs : List ℕ) :
    Pr{let s ← xs.foldlM (fun acc x => do
        let b ← $ᵗ Bool
        pure (if b then acc + 2 * x else acc)) 0}[Even s] = 1 := by
  open scoped OracleComp.Lower.Pointwise in
    pvcgen inv (fun _ _ acc => 𝟙⟦Even acc⟧)
  all_goals simp [wp_norm, pvcgen_finish]
  · split_ifs <;> simp_all [Nat.even_add]

/-! ## Transformer layers

Programs over `ExceptT`, `StateT` and `ReaderT`, alone or stacked, with and without a draw. A
`for` loop over `StateT` takes an invariant that is also a function of the program state. -/

example :
    Pr{let z ← (do let x ← pure 3; if x > 5 then throw "big" else pure x :
      ExceptT String ProbComp ℕ).run}[z = .ok 3] = 1 := by
  open scoped OracleComp.Lower.Pointwise in
    pvcgen; simp [wp_norm, pvcgen_finish]

example :
    Pr{let z ← (do let b ← liftM ($ᵗ Bool); if b && !b then throw "never" else pure b :
      ExceptT String ProbComp Bool).run}[z ≠ .error "never"] = 1 := by
  open scoped OracleComp.Lower.Pointwise in
    pvcgen; simp [wp_norm, pvcgen_finish]

example (s₀ : ℕ) :
    Pr{let z ← (do let s ← get; set (s + 1); pure s : StateT ℕ ProbComp ℕ).run s₀}[
      z = (s₀, s₀ + 1)] = 1 := by
  simp only [wp_goal, pvcgen_bridge]
  open scoped OracleComp.Lower in
    rw [StateT.wp_run_eq]
    vcgen

example (s₀ : ℕ) :
    Pr{let z ← (do let b ← liftM ($ᵗ Bool); modify (· + 1); pure b :
      StateT ℕ ProbComp Bool).run s₀}[z.2 = s₀ + 1] = 1 := by
  simp only [wp_goal, pvcgen_bridge]
  open scoped OracleComp.Lower OracleComp.Lower.Pointwise in
    rw [StateT.wp_run_eq]
    vcgen

example (r : ℕ) :
    Pr{let z ← (do let x ← read; pure (x + 1) : ReaderT ℕ ProbComp ℕ).run r}[z = r + 1] = 1 := by
  simp only [wp_goal, pvcgen_bridge]
  open scoped OracleComp.Lower in
    rw [ReaderT.wp_run_eq]
    vcgen

example :
    Pr{let z ← ((do modify (· + 1); let s ← get; if s = 0 then throw "zero" else pure s :
      StateT ℕ (ExceptT String ProbComp) ℕ).run 0).run}[z = .ok (1, 1)] = 1 := by
  simp [StateT.run_bind, StateT.run_modify, StateT.run_get]

/-- A `for` loop over `StateT` that adds `2 * x` or nothing keeps its state even. -/
example (xs : List ℕ) :
    Pr{let z ← (do for x in xs do
        let b ← liftM ($ᵗ Bool)
        if b then modify (· + 2 * x) : StateT ℕ ProbComp Unit).run 0}[Even z.2] = 1 := by
  simp only [wp_goal, pvcgen_bridge]
  open scoped OracleComp.Lower OracleComp.Lower.Pointwise in
    rw [StateT.wp_run_eq]
    vcgen invariants · (fun _ _ _ s => 𝟙⟦Even s⟧)
  all_goals simp_all [wp_norm, pvcgen_finish, Nat.even_add]

end VCVioTest.ProgramLogic.NorthStar.Structure
