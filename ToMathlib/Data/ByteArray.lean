/-
Copyright (c) 2026 Quang Dao, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Alexander Hicks
-/

module

/-!
# Lemmas about `ByteArray`

`ByteArray.toList` builds its list by an accumulator loop over the indices. This file identifies
that list with the list of the underlying `Array UInt8`, so facts about `ByteArray.data` transfer
to `ByteArray.toList`.

It also evaluates defaulting reads `a[i]!` of appends and `extract` windows, and turns a loop of
repeated pushes into a single append.
-/

public section

namespace ByteArray

/-- The accumulator loop underlying `ByteArray.toList` reverses its accumulator onto the bytes
from index `i` on. -/
theorem toList_loop_eq (bs : ByteArray) (i : Nat) (acc : List UInt8) :
    toList.loop bs i acc = acc.reverse ++ bs.data.toList.drop i := by
  fun_induction toList.loop bs i acc with
  | case1 i acc h ih =>
      rw [ih]
      have hi : i < bs.data.toList.length := by rw [Array.length_toList]; exact h
      rw [List.drop_eq_getElem_cons hi]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 2
      cases bs with
      | mk bs =>
        change bs[i]! = _
        rw [getElem!_pos bs i (show i < bs.size from h), Array.getElem_toList]
  | case2 i acc h =>
      have : bs.data.toList.length ≤ i := by
        rw [Array.length_toList]; exact Nat.le_of_not_lt h
      rw [List.drop_eq_nil_of_le this]; simp

/-- `ByteArray.toList` lists the bytes of the underlying array. -/
theorem toList_eq_toList_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  rw [toList, toList_loop_eq]; simp

/-! ## Defaulting reads of appends and windows -/

/-- A defaulting read below the size of the left operand reads the left operand. -/
theorem getElem!_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos (a ++ b) i (by simp only [size_append]; omega), getElem!_pos a i h,
    getElem_append_left h]

/-- A defaulting read past the left operand reads the right operand, including reads past the
end of both. -/
theorem getElem!_append_right (a b : ByteArray) (i : Nat) : (a ++ b)[a.size + i]! = b[i]! := by
  by_cases h : i < b.size
  · rw [getElem!_pos (a ++ b) _ (by simp only [size_append]; omega), getElem!_pos b i h,
      getElem_append_right (by omega)]
    simp
  · rw [getElem!_neg (a ++ b) _ (by simp only [size_append]; omega), getElem!_neg b i h]

/-- A defaulting read inside the requested window of `extract` reads the original array, whether
or not the window fits inside it. -/
theorem getElem!_extract (a : ByteArray) {start stop i : Nat} (h : start + i < stop) :
    (a.extract start stop)[i]! = a[start + i]! := by
  by_cases hi : start + i < a.size
  · rw [getElem!_pos (a.extract start stop) i (by simp only [size_extract]; omega),
      getElem!_pos a _ hi, getElem_extract]
  · rw [getElem!_neg (a.extract start stop) i (by simp only [size_extract]; omega),
      getElem!_neg a _ hi]

/-! ## Repeated pushes -/

/-- Pushing the same byte once per list element appends that many copies of it. -/
theorem foldl_push_eq_append {α : Type _} (l : List α) (b : ByteArray) (x : UInt8) :
    l.foldl (fun out _ => out.push x) b = b ++ ⟨Array.replicate l.length x⟩ := by
  induction l generalizing b with
  | nil => ext1; simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    ext1
    simp [Array.replicate_succ']

end ByteArray
