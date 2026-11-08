/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Data.Nat.Notation
import Mathlib.Data.List.Basic
import ToMathlib.Data.ByteArray

/-!
# Merkle–Damgård iteration over byte strings

A Merkle–Damgård hash pads its input to a whole number of fixed-size blocks and folds a
compression function over them. This file states that iteration once, for any block size `bs`
and any compression function `c : σ → ByteArray → ℕ → σ` that reads its block at a byte offset.

* `foldBlocks bs c st m` folds `c` over the offsets of the complete `bs`-byte blocks of `m`.
* `blocks bs m` lists those blocks as byte strings; `getElem_blocks` gives the `b`-th block and
  `flatMap_data_toList_blocks_of_mod_eq_zero` concatenates them back to `m`.
* `ReadsBlock bs c` says that `c` depends only on the `bs` bytes at its offset.

For a compression function satisfying `ReadsBlock`, `foldBlocks_eq_foldl_blocks` folds over the
block list instead of over offsets, and `foldBlocks_append` splits the fold at a block boundary,
the iteration step of an induction over blocks. The SHA-2 instances are in
`VCVio.Algorithms.Sha2.Iteration`.
-/

public section

universe u

namespace VCVio.Algorithms.MerkleDamgard

variable {σ : Type u}

/-- Fold the compression function `c` over the complete `bs`-byte blocks of `m`, in order,
addressing each block by its byte offset. Bytes after the last complete block are ignored. -/
@[expose] def foldBlocks (bs : ℕ) (c : σ → ByteArray → ℕ → σ) (st : σ) (m : ByteArray) : σ :=
  (List.range (m.size / bs)).foldl (fun st b => c st m (b * bs)) st

/-- The complete `bs`-byte blocks of `m`, in order. Bytes after the last complete block are
dropped. -/
@[expose] def blocks (bs : ℕ) (m : ByteArray) : List ByteArray :=
  (List.range (m.size / bs)).map fun b => m.extract (b * bs) (b * bs + bs)

/-- The compression function `c` reads only the `bs` bytes starting at its offset: two calls whose
blocks agree byte for byte return the same state. -/
@[expose] def ReadsBlock (bs : ℕ) (c : σ → ByteArray → ℕ → σ) : Prop :=
  ∀ (st : σ) (m m' : ByteArray) (base base' : ℕ),
    (∀ i < bs, m[base + i]! = m'[base' + i]!) → c st m base = c st m' base'

@[simp] theorem length_blocks (bs : ℕ) (m : ByteArray) : (blocks bs m).length = m.size / bs := by
  simp [blocks]

private theorem mul_add_le_of_lt_div {bs b n : ℕ} (h : b < n / bs) : b * bs + bs ≤ n := by
  have hbs : 0 < bs := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  have := (Nat.le_div_iff_mul_le hbs).1 h
  rwa [Nat.succ_mul] at this

/-- Every listed block has exactly `bs` bytes. -/
theorem size_of_mem_blocks {bs : ℕ} {m blk : ByteArray} (h : blk ∈ blocks bs m) :
    blk.size = bs := by
  simp only [blocks, List.mem_map, List.mem_range] at h
  obtain ⟨b, hb, rfl⟩ := h
  have := mul_add_le_of_lt_div hb
  simp only [ByteArray.size_extract]
  omega

/-- The `b`-th listed block is the window of `m` starting at byte `b * bs`. -/
theorem getElem_blocks (bs : ℕ) (m : ByteArray) (b : ℕ) (h : b < (blocks bs m).length) :
    (blocks bs m)[b] = m.extract (b * bs) (b * bs + bs) := by
  simp [blocks]

/-- Concatenating the listed blocks gives the bytes of `m` up to the last complete block. -/
theorem flatMap_data_toList_blocks (bs : ℕ) (m : ByteArray) :
    (blocks bs m).flatMap (fun blk => blk.data.toList) = m.data.toList.take (m.size / bs * bs) := by
  simp only [blocks, List.flatMap_map]
  induction m.size / bs with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.take_add]
    simp [ByteArray.data_extract, Array.toList_extract, List.extract]

/-- The blocks of a block-aligned byte string concatenate back to it. -/
theorem flatMap_data_toList_blocks_of_mod_eq_zero {bs : ℕ} {m : ByteArray}
    (h : m.size % bs = 0) : (blocks bs m).flatMap (fun blk => blk.data.toList) = m.data.toList := by
  rw [flatMap_data_toList_blocks, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
  exact List.take_of_length_le (by simp)

/-- A block-local compression function reads the window at offset `base` as a block at
offset `0`. -/
theorem ReadsBlock.eq_extract {bs : ℕ} {c : σ → ByteArray → ℕ → σ} (hc : ReadsBlock bs c)
    (st : σ) (m : ByteArray) (base : ℕ) :
    c st m base = c st (m.extract base (base + bs)) 0 :=
  hc st m _ base 0 fun i hi => by
    rw [Nat.zero_add, ByteArray.getElem!_extract m (by omega)]

/-- Folding over block offsets is folding over the listed blocks, each read at offset `0`. -/
theorem foldBlocks_eq_foldl_blocks {bs : ℕ} {c : σ → ByteArray → ℕ → σ} (hc : ReadsBlock bs c)
    (st : σ) (m : ByteArray) :
    foldBlocks bs c st m = (blocks bs m).foldl (fun st blk => c st blk 0) st := by
  simp only [foldBlocks, blocks, List.foldl_map]
  exact List.foldl_ext _ _ _ fun st b _ => hc.eq_extract st m (b * bs)

/-- The number of complete blocks of an append whose left part is block-aligned. -/
private theorem size_append_div {bs : ℕ} {a b : ByteArray} (ha : a.size % bs = 0) :
    (a ++ b).size / bs = a.size / bs + b.size / bs := by
  rcases Nat.eq_zero_or_pos bs with rfl | hbs
  · simp
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ha
  rw [ByteArray.size_append, hq, Nat.mul_comm bs q, Nat.mul_div_cancel q hbs,
    Nat.add_comm, Nat.add_mul_div_right _ _ hbs, Nat.add_comm]

/-- Folding over a block-aligned append folds over the left part, then the right part. -/
theorem foldBlocks_append {bs : ℕ} {c : σ → ByteArray → ℕ → σ} (hc : ReadsBlock bs c)
    (st : σ) {a b : ByteArray} (ha : a.size % bs = 0) :
    foldBlocks bs c st (a ++ b) = foldBlocks bs c (foldBlocks bs c st a) b := by
  have hsize : a.size / bs * bs = a.size := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)
  simp only [foldBlocks, size_append_div ha, List.range_add, List.foldl_append, List.foldl_map]
  rw [List.foldl_ext (fun st i => c st (a ++ b) (i * bs)) (fun st i => c st a (i * bs)) st
    fun st i hi => hc st _ _ _ _ fun j hj => ?_]
  · refine List.foldl_ext _ _ _ fun st i _ => hc st _ _ _ _ fun j _ => ?_
    rw [Nat.add_mul, hsize, Nat.add_assoc, ByteArray.getElem!_append_right]
  · have := mul_add_le_of_lt_div (List.mem_range.1 hi)
    exact ByteArray.getElem!_append_left (by omega)

/-- The blocks of a block-aligned append are the blocks of each part. -/
theorem blocks_append {bs : ℕ} {a b : ByteArray} (ha : a.size % bs = 0) :
    blocks bs (a ++ b) = blocks bs a ++ blocks bs b := by
  have hsize : a.size / bs * bs = a.size := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)
  simp only [blocks, size_append_div ha, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have := mul_add_le_of_lt_div (List.mem_range.1 hi)
    rw [ByteArray.extract_append, (ByteArray.extract_eq_empty_iff (b := b)).2 (by omega),
      ByteArray.append_empty]
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Nat.add_mul, hsize]
    rw [ByteArray.extract_append, (ByteArray.extract_eq_empty_iff (b := a)).2 (by omega),
      ByteArray.empty_append]
    congr 1 <;> omega

end VCVio.Algorithms.MerkleDamgard
