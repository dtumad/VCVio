/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.IndexedLog
public import PolyFun.PFunctor.Free.Path.Execution

/-!
# Reading dependent entries by position

The first reply decides whether the reader asks a second question with a different answer
type. Check the sequence of probes on success and when the first cell is wrong.
-/

public section

open OracleComp OracleSpec PFunctor

namespace VCVioTest.IndexedLog

/-- A Boolean gate and a numeric payload. -/
abbrev replies := OracleSpec.ofFn fun k : Bool => if k then ℕ else Bool

private abbrev Cells := ℕ →ₒ Option (Sigma replies)

private def entries : QueryLog replies := [⟨false, true⟩, ⟨true, (7 : ℕ)⟩, ⟨true, (9 : ℕ)⟩]

private def readPair (index : Bool → ℕ) : OracleComp Cells (Option ℕ) :=
  let src : PFunctor := ⟨Bool, fun k => Option (replies.Range k)⟩
  let p : FreeM src (Option ℕ) := do
    match ← (FreeM.lift (P := src) false : FreeM src (Option Bool)) with
    | some true => FreeM.lift (P := src) true
    | _ => pure none
  p.mapLens (QueryLog.indexedLens replies id index)

private def answer : QueryImpl Cells Id := QueryImpl.ofFn fun i => entries[i]?

private def probes (index : Bool → ℕ) : List ℕ :=
  let p := readPair index
  FreeM.Path.positions p (FreeM.Path.ofHandler (fun i : ℕ => entries[i]?) p)

private def first : Bool → ℕ := fun b => if b then 1 else 0

example : evalWithAnswerFn answer (readPair first) = some 7 := rfl

example : probes first = [0, 1] := rfl

-- The key at position one is wrong for the initial request.
example : evalWithAnswerFn answer (readPair (fun _ => 1)) = none := rfl

example : probes (fun _ => 1) = [1] := rfl

example : evalWithAnswerFn answer (readPair fun b => if b then 3 else 0) = none := rfl

-- A matching key can give a different answer from a first-match lookup.
example : evalWithAnswerFn answer (readPair fun b => if b then 2 else 0) = some 9 := rfl

example : entries.lookup? true = some (7 : ℕ) := rfl

/-- When the key is present at this position in a consistent log, indexed and
first-match lookup return the same dependent answer. -/
theorem consistent_lookup (log : QueryLog replies) (h : log.Consistent) (key : Bool) (i : ℕ)
    (y : replies.Range key) (hit : log[i]? = some ⟨key, y⟩) :
    log.lookup? key = (QueryLog.indexedLens replies id (fun _ => i)).toFunB key log[i]? := by
  exact ((h.lookup?_eq_some_iff key y).mpr (List.mem_of_getElem? hit)).trans
    ((QueryLog.indexedLens_eq_some_iff id (fun _ => i) key _ y).mpr hit).symm

end VCVioTest.IndexedLog
