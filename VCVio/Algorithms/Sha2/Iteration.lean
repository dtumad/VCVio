/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.Algorithms.MerkleDamgard
public import VCVio.Algorithms.Sha2.Padding
import Mathlib.Data.List.Basic

/-!
# SHA-2 as a Merkle–Damgård fold

`sha256Family` and `sha512Family` iterate their compression functions with imperative loops over
block offsets. This file restates them as `MerkleDamgard.foldBlocks`, a left fold of the
compression function over the 64-byte (respectively 128-byte) blocks of the padded message.

* `sha256Family_eq_foldBlocks`: the loop is `foldBlocks 64 compress` over `pad msg`.
* `readsBlock_compress`: `compress` reads only the 64 bytes at its offset.
* `sha256Family_eq_foldl_blocks`: the fold over the explicit list `blocks 64 (pad msg)`, each block
  compressed at offset `0`; `length_blocks_pad` counts `(msg.size + 9 + 63) / 64` blocks.
* `flatMap_bytesToBitsBE_blocks_pad`: the bits of those blocks, concatenated, are
  `padBits 512 32` of the message bits.
* `size_foldBlocks_compress`: an eight-word state stays eight words long, as the block-level
  agreement with a word-level specification requires.

The SHA-384 and SHA-512 analogues use `compress512`, `pad512` and 128-byte blocks.
-/

public section

namespace VCVio.Algorithms.Sha2

open Encoding MerkleDamgard

/-! ## SHA-224 and SHA-256 -/

@[simp] theorem size_compress (st : Array UInt32) (m : ByteArray) (base : ℕ) :
    (compress st m base).size = 8 := by
  simp [compress, feedForward256]

/-- The 64-round SHA-256 compression function reads exactly the 64 bytes at its offset. -/
theorem readsBlock_compress : ReadsBlock 64 compress := by
  intro st m m' base base' h
  have hword (t : ℕ) (ht : t < 16) : readWord256 m base t = readWord256 m' base' t := by
    simp only [readWord256]
    rw [Nat.add_assoc base, Nat.add_assoc base', Nat.add_assoc base, Nat.add_assoc base',
      Nat.add_assoc base, Nat.add_assoc base', h (t * 4) (by omega), h (t * 4 + 1) (by omega),
      h (t * 4 + 2) (by omega), h (t * 4 + 3) (by omega)]
  have hload : loadSchedule256 m base = loadSchedule256 m' base' := by
    simp only [loadSchedule256, Std.Legacy.Range.forIn_eq_forIn_range',
      List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
    refine List.foldl_ext _ _ _ fun w t ht => ?_
    rw [hword t (by simp [List.mem_range'] at ht; omega)]
  simp only [compress, hload]

/-- `sha256Family` folds `compress` over the 64-byte block offsets of the padded message. -/
theorem sha256Family_eq_foldBlocks (initial : Array UInt32) (outLen : ℕ) (msg : ByteArray) :
    sha256Family initial outLen msg =
      (stateBytes32 (foldBlocks 64 compress initial (pad msg))).extract 0 outLen := by
  simp only [sha256Family, foldBlocks, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, List.range_eq_range', Std.Legacy.Range.size, pure_bind,
    Id.run_pure]
  simp

/-- `sha256Family` folds `compress` over the 64-byte blocks of the padded message, compressing
each block at offset `0`. -/
theorem sha256Family_eq_foldl_blocks (initial : Array UInt32) (outLen : ℕ) (msg : ByteArray) :
    sha256Family initial outLen msg =
      (stateBytes32 ((blocks 64 (pad msg)).foldl (fun st blk => compress st blk 0) initial)).extract
        0 outLen := by
  rw [sha256Family_eq_foldBlocks, foldBlocks_eq_foldl_blocks readsBlock_compress]

/-- SHA-256 is the serialized Merkle–Damgård fold of `compress` from `iv` over the padded
blocks. -/
theorem sha256_eq_foldl_blocks (msg : ByteArray) :
    sha256 msg =
      stateBytes32 ((blocks 64 (pad msg)).foldl (fun st blk => compress st blk 0) iv) := by
  rw [sha256, sha256Family_eq_foldl_blocks, ← stateBytes32_size, ByteArray.extract_zero_size]

/-- SHA-224 is the first 28 bytes of the serialized fold of `compress` from `iv224` over the padded
blocks. -/
theorem sha224_eq_foldl_blocks (msg : ByteArray) :
    sha224 msg =
      (stateBytes32 ((blocks 64 (pad msg)).foldl (fun st blk => compress st blk 0) iv224)).extract
        0 28 :=
  sha256Family_eq_foldl_blocks iv224 28 msg

/-- SHA-256 padding yields `(msg.size + 9 + 63) / 64` blocks. -/
theorem length_blocks_pad (msg : ByteArray) :
    (blocks 64 (pad msg)).length = (msg.size + 9 + 63) / 64 := by
  rw [length_blocks, size_pad_div]

/-- The bits of the padded blocks, concatenated, are the FIPS 180-4 padding of the message bits:
the byte-level form of Foundation's `parse (pad M)`. -/
theorem flatMap_bytesToBitsBE_blocks_pad (msg : ByteArray) :
    (blocks 64 (pad msg)).flatMap (fun blk => bytesToBitsBE blk.data.toList) =
      padBits 512 32 (bytesToBitsBE msg.data.toList) := by
  rw [← bytesToBitsBE_pad, ← flatMap_data_toList_blocks_of_mod_eq_zero (size_pad_mod msg)]
  simp only [bytesToBitsBE, List.flatMap_assoc]

/-- Compressing from an eight-word state keeps an eight-word state. -/
theorem size_foldBlocks_compress {st : Array UInt32} (hst : st.size = 8) (m : ByteArray) :
    (foldBlocks 64 compress st m).size = 8 := by
  simp only [foldBlocks]
  induction List.range (m.size / 64) generalizing st with
  | nil => exact hst
  | cons b l ih => exact ih (size_compress _ _ _)

/-! ## SHA-384 and SHA-512 -/

/-- The big-endian word that `compress512` loads from the eight bytes at offset `o`. -/
private def loadWord512 (m : ByteArray) (o : ℕ) : UInt64 :=
  (m[o]!).toUInt64 <<< 56 ||| (m[o + 1]!).toUInt64 <<< 48 |||
    (m[o + 2]!).toUInt64 <<< 40 ||| (m[o + 3]!).toUInt64 <<< 32 |||
    (m[o + 4]!).toUInt64 <<< 24 ||| (m[o + 5]!).toUInt64 <<< 16 |||
    (m[o + 6]!).toUInt64 <<< 8 ||| (m[o + 7]!).toUInt64

/-- The 80-round SHA-512 compression function reads exactly the 128 bytes at its offset. -/
theorem readsBlock_compress512 : ReadsBlock 128 compress512 := by
  intro st m m' base base' h
  have hload : (List.range' 0 16).foldl (fun (w : Array UInt64) t => w.set! t
        (loadWord512 m (base + t * 8))) (Array.replicate 80 0) =
      (List.range' 0 16).foldl (fun (w : Array UInt64) t => w.set! t
        (loadWord512 m' (base' + t * 8))) (Array.replicate 80 0) := by
    refine List.foldl_ext _ _ _ fun w t ht => ?_
    simp only [List.mem_range'_1] at ht
    simp only [loadWord512, Nat.add_assoc base, Nat.add_assoc base']
    rw [h (t * 8) (by omega), h (t * 8 + 1) (by omega), h (t * 8 + 2) (by omega),
      h (t * 8 + 3) (by omega), h (t * 8 + 4) (by omega), h (t * 8 + 5) (by omega),
      h (t * 8 + 6) (by omega), h (t * 8 + 7) (by omega)]
  simp only [loadWord512] at hload
  simp only [compress512, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    hload]

/-- `sha512Family` folds `compress512` over the 128-byte block offsets of the padded message. -/
theorem sha512Family_eq_foldBlocks (initial : Array UInt64) (outLen : ℕ) (msg : ByteArray) :
    sha512Family initial outLen msg =
      (stateBytes64 (foldBlocks 128 compress512 initial (pad512 msg))).extract 0 outLen := by
  simp only [sha512Family, foldBlocks, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, List.range_eq_range', Std.Legacy.Range.size, pure_bind,
    Id.run_pure]
  simp

/-- `sha512Family` folds `compress512` over the 128-byte blocks of the padded message, compressing
each block at offset `0`. -/
theorem sha512Family_eq_foldl_blocks (initial : Array UInt64) (outLen : ℕ) (msg : ByteArray) :
    sha512Family initial outLen msg =
      (stateBytes64 ((blocks 128 (pad512 msg)).foldl (fun st blk => compress512 st blk 0)
        initial)).extract 0 outLen := by
  rw [sha512Family_eq_foldBlocks, foldBlocks_eq_foldl_blocks readsBlock_compress512]

/-- SHA-512 is the serialized Merkle–Damgård fold of `compress512` from `iv512` over the padded
blocks. -/
theorem sha512_eq_foldl_blocks (msg : ByteArray) :
    sha512 msg =
      stateBytes64
        ((blocks 128 (pad512 msg)).foldl (fun st blk => compress512 st blk 0) iv512) := by
  rw [sha512, sha512Family_eq_foldl_blocks, ← stateBytes64_size, ByteArray.extract_zero_size]

/-- The bits of the SHA-512-padded blocks, concatenated, are the FIPS 180-4 padding of the
message bits with 1024-bit blocks. -/
theorem flatMap_bytesToBitsBE_blocks_pad512 (msg : ByteArray) :
    (blocks 128 (pad512 msg)).flatMap (fun blk => bytesToBitsBE blk.data.toList) =
      padBits 1024 64 (bytesToBitsBE msg.data.toList) := by
  rw [← bytesToBitsBE_pad512, ← flatMap_data_toList_blocks_of_mod_eq_zero (size_pad512_mod msg)]
  simp only [bytesToBitsBE, List.flatMap_assoc]

/-- SHA-512 padding yields `(msg.size + 17 + 127) / 128` blocks. -/
theorem length_blocks_pad512 (msg : ByteArray) :
    (blocks 128 (pad512 msg)).length = (msg.size + 17 + 127) / 128 := by
  rw [length_blocks, size_pad512_div]

end VCVio.Algorithms.Sha2
