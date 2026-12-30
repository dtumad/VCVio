/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.QueryLog
public import VCVio.OracleComp.QueryTracking.QueryLogCheck

/-!
# Reading a dependent query log at known positions

A client knows the key and position of each reply it wants. `QueryLog.indexedLens` reduces
a lookup to one cell read, rejecting a missing cell or one carrying the wrong key.
`lookup?_eq_indexedLens_iff` states exactly when this gives the earliest logged answer.
The log can repeat a key and need not be consistent.

The position counts entries from zero. The reduction counts one probe, independently
of how the handler addresses a cell or computes the equality test.
-/

public section

namespace OracleSpec.QueryLog

universe u v w

variable {ι : Type u} {spec : OracleSpec.{u, v} ι}

theorem consistent_of_nodup_keys {log : QueryLog spec} (distinct : (log.map Sigma.fst).Nodup) :
    log.Consistent :=
  fun _ hx _ hy he => List.inj_on_of_nodup_map distinct hx hy he

variable [DecidableEq ι]

private theorem exists_lookup?_eq_some_of_mem {log : QueryLog spec} (e : Sigma spec)
    (he : e ∈ log) : ∃ y, log.lookup? e.1 = some y := by
  rw [lookup?_eq_getQueryValue?, ← Option.isSome_iff_exists]
  exact getQueryValue?_isSome_of_lt _ _ _
    (List.length_pos_iff.mpr ((getQ_ne_nil_iff_mem_map_fst log _).mpr (List.mem_map_of_mem he)))

/-- Even with repeated keys, a consistent log gives the same answer at every occurrence. -/
theorem Consistent.lookup?_eq_some_iff {log : QueryLog spec} (h : log.Consistent)
    (t : ι) (v : spec.Range t) :
    log.lookup? t = some v ↔ ⟨t, v⟩ ∈ log := by
  refine ⟨mem_of_lookup?_eq_some log t v, ?_⟩
  intro he
  obtain ⟨y, hy⟩ := exists_lookup?_eq_some_of_mem _ he
  have eq := h _ (mem_of_lookup?_eq_some log t y hy) _ he rfl
  exact hy.trans (congrArg some (eq_of_heq (Sigma.mk.inj eq).2))

variable {κ : Type w} (key : κ → ι) (index : κ → ℕ)

/-- Read one cell at the proposed position. The key check transports the cell's response
to the required type. -/
@[expose] def indexedLens (spec : OracleSpec.{u, v} ι) (key : κ → ι) (index : κ → ℕ) :
    PFunctor.Lens ⟨κ, fun q => Option (spec.Range (key q))⟩
      ⟨ℕ, fun _ => Option (Sigma spec)⟩ where
  toFunA := index
  toFunB q cell := cell.bind fun e => if h : e.1 = key q then some (h ▸ e.2) else none

/-- A successful probe certifies the entire key and answer pair. -/
theorem indexedLens_eq_some_iff (q : κ) (cell : Option (Sigma spec)) (y : spec.Range (key q)) :
    (indexedLens spec key index).toFunB q cell = some y ↔ cell = some ⟨key q, y⟩ := by
  rcases cell with _ | ⟨t, u⟩
  · simp [indexedLens]
  by_cases h : t = key q
  · subst t
    simp [indexedLens]
  · simp [indexedLens, h]

/-- An index implements a first-match lookup exactly when it points to the right pair
for each successful lookup. No constraint on the index is needed when the key is absent. -/
theorem lookup?_eq_indexedLens_iff (log : QueryLog spec) (q : κ) :
    log.lookup? (key q) = (indexedLens spec key index).toFunB q log[index q]? ↔
      ∀ y, log.lookup? (key q) = some y → log[index q]? = some ⟨key q, y⟩ := by
  constructor
  · intro h y hy
    exact (indexedLens_eq_some_iff key index q _ y).mp (h.symm.trans hy)
  · intro h
    cases ha : log.lookup? (key q) with
    | some y => exact ((indexedLens_eq_some_iff key index q _ y).mpr (h y ha)).symm
    | none =>
      cases hb : (indexedLens spec key index).toFunB q log[index q]? with
      | none => rfl
      | some y =>
        have he := List.mem_of_getElem? ((indexedLens_eq_some_iff key index q _ y).mp hb)
        obtain ⟨_, hy⟩ := exists_lookup?_eq_some_of_mem _ he
        cases ha.symm.trans hy

end OracleSpec.QueryLog
