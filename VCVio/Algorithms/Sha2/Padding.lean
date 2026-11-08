/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.Algorithms.Sha2
import ToMathlib.Data.ByteArray

/-!
# SHA-2 padding without loops

`pad` and `pad512` build their output with an imperative loop of zero-byte pushes. This file
states each as one append and derives its size.

* `pad_eq_append`: `pad msg` is `msg`, the byte `0x80`, `(64 - (msg.size + 9) % 64) % 64` zero
  bytes, and the 64-bit big-endian encoding of `8 * msg.size`.
* `size_pad_mod`, `size_pad_div`: the padded size is a multiple of 64, with
  `(msg.size + 9 + 63) / 64` blocks.
* `bytesToBitsBE_pad`: at bit level, `pad` is FIPS 180-4 padding `padBits 512 32`, the shape of
  Foundation's Cryptol `pad`.

The `pad512` lemmas are the 128-byte analogues.

The length field holds `8 * msg.size` modulo `2 ^ 64` (respectively `2 ^ 128`), so these
equations hold for every message. FIPS 180-4 admits only messages shorter than `2 ^ 64` bits
(respectively `2 ^ 128` bits), which is also the constraint `2 * w >= width l` on Foundation's
`pad`; `toNat_toUInt64_mul_eight` reads the length field back as `8 * msg.size` below that
bound.
-/

public section

namespace VCVio.Algorithms.Sha2

open Encoding

/-! ## Big-endian length fields -/

@[simp] theorem size_u64be (x : UInt64) : (u64be x).size = 8 := rfl

/-- `u64be` is the eight-byte big-endian encoding of the word's value. -/
theorem data_toList_u64be (x : UInt64) : (u64be x).data.toList = natToBytesBE x.toNat 8 := by
  simp only [u64be, natToBytesBE, List.range_succ, List.range_zero]
  simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.cons.injEq,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.1
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

/-- `pad`'s length computation `msg.size.toUInt64 * 8` is the bit length reduced modulo
`2 ^ 64`. -/
theorem toUInt64_mul_eight (n : ℕ) : n.toUInt64 * 8 = (8 * n).toUInt64 := by
  rw [Nat.mul_comm]
  exact (UInt64.ofNat_mul n 8).symm

/-- Below FIPS 180-4's message bound, the 64-bit length field holds the exact bit length. -/
theorem toNat_toUInt64_mul_eight {n : ℕ} (h : 8 * n < 2 ^ 64) :
    (n.toUInt64 * 8).toNat = 8 * n := by
  rw [toUInt64_mul_eight, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

/-! ## SHA-224 and SHA-256 padding -/

/-- SHA-256 padding is the message, `0x80`, `(64 - (msg.size + 9) % 64) % 64` zero bytes, and the
big-endian 64-bit bit length. -/
theorem pad_eq_append (msg : ByteArray) :
    pad msg = msg ++ ⟨#[0x80]⟩ ++ ⟨Array.replicate ((64 - (msg.size + 9) % 64) % 64) 0⟩ ++
      u64be (8 * msg.size).toUInt64 := by
  simp only [pad, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ByteArray.foldl_push_eq_append, List.length_range',
    Std.Legacy.Range.size, toUInt64_mul_eight]
  have hz : ((56 + 64 - (msg.size + 1) % 64) % 64 - 0 + 1 - 1) / 1 =
      (64 - (msg.size + 9) % 64) % 64 := by omega
  rw [hz]
  congr 2
  ext1
  simp

/-- The bytes of `pad msg`, with the length field as the generic big-endian encoding. -/
theorem data_toList_pad (msg : ByteArray) :
    (pad msg).data.toList = msg.data.toList ++
      0x80 :: List.replicate ((64 - (msg.size + 9) % 64) % 64) 0 ++
        natToBytesBE (8 * msg.size) 8 := by
  rw [pad_eq_append]
  simp only [ByteArray.data_append, Array.toList_append, data_toList_u64be, Nat.toUInt64_eq,
    UInt64.toNat_ofNat', List.append_assoc]
  rw [show (2 : ℕ) ^ 64 = 256 ^ 8 from rfl, natToBytesBE_mod_pow]
  simp

theorem size_pad (msg : ByteArray) :
    (pad msg).size = msg.size + 9 + (64 - (msg.size + 9) % 64) % 64 := by
  rw [pad_eq_append]
  simp only [ByteArray.size_append, size_u64be]
  change msg.size + 1 + (Array.replicate _ _).size + 8 = _
  rw [Array.size_replicate]
  omega

/-- The padded message has a whole number of 64-byte blocks. -/
theorem size_pad_mod (msg : ByteArray) : (pad msg).size % 64 = 0 := by
  rw [size_pad]; omega

/-- The padded message has `⌈(msg.size + 9) / 64⌉` blocks. -/
theorem size_pad_div (msg : ByteArray) : (pad msg).size / 64 = (msg.size + 9 + 63) / 64 := by
  rw [size_pad]; omega

theorem size_pad_eq (msg : ByteArray) : (pad msg).size = (msg.size + 9 + 63) / 64 * 64 := by
  rw [size_pad]; omega

/-! ## Bit-level padding -/

/-- FIPS 180-4 padding of a bit string, in the shape of Foundation's Cryptol `pad`{m, w}`: the
message `M`, a one bit, `(ℓ + 1 + 2 * w) %^ m` zero bits, and `ℓ` as a `2 * w`-bit big-endian
number, where `ℓ = M.length` and `x %^ m = (m - x % m) % m` is Cryptol's ceiling remainder. -/
@[expose] def padBits (m w : ℕ) (M : List Bool) : List Bool :=
  M ++ true :: List.replicate ((m - (M.length + 1 + 2 * w) % m) % m) false ++
    natBitsBE (2 * w) M.length

/-- At bit level, SHA-256 padding is FIPS 180-4 padding with 512-bit blocks and 32-bit words. -/
theorem bytesToBitsBE_pad (msg : ByteArray) :
    bytesToBitsBE (pad msg).data.toList = padBits 512 32 (bytesToBitsBE msg.data.toList) := by
  rw [data_toList_pad, padBits, length_bytesToBitsBE, Array.length_toList, ByteArray.size_data]
  have h0 : natBitsBE 8 (UInt8.toNat 0) = List.replicate 8 false := rfl
  have h128 : natBitsBE 8 (UInt8.toNat 0x80) = true :: List.replicate 7 false := rfl
  simp only [bytesToBitsBE_append, bytesToBitsBE_cons, bytesToBitsBE_replicate,
    bytesToBitsBE_natToBytesBE, h0, h128, List.flatten_replicate_replicate]
  have hk : (512 - (8 * msg.size + 1 + 2 * 32) % 512) % 512 =
      7 + (64 - (msg.size + 9) % 64) % 64 * 8 := by omega
  rw [hk, List.replicate_add]
  simp only [List.append_assoc, List.cons_append]

/-! ## SHA-384 and SHA-512 padding -/

/-- SHA-512 padding is the message, `0x80`, `(128 - (msg.size + 17) % 128) % 128` zero bytes, and
the big-endian 128-bit bit length. -/
theorem pad512_eq_append (msg : ByteArray) :
    pad512 msg = msg ++ ⟨#[0x80]⟩ ++ ⟨Array.replicate ((128 - (msg.size + 17) % 128) % 128) 0⟩ ++
      ⟨(natToBytesBE (8 * msg.size) 16).toArray⟩ := by
  simp only [pad512, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ByteArray.foldl_push_eq_append, List.length_range',
    Std.Legacy.Range.size]
  have hz : ((112 + 128 - (msg.size + 1) % 128) % 128 - 0 + 1 - 1) / 1 =
      (128 - (msg.size + 17) % 128) % 128 := by omega
  rw [hz]
  congr 2
  ext1
  simp

/-- The bytes of `pad512 msg`. -/
theorem data_toList_pad512 (msg : ByteArray) :
    (pad512 msg).data.toList = msg.data.toList ++
      0x80 :: List.replicate ((128 - (msg.size + 17) % 128) % 128) 0 ++
        natToBytesBE (8 * msg.size) 16 := by
  rw [pad512_eq_append]
  simp

theorem size_pad512 (msg : ByteArray) :
    (pad512 msg).size = msg.size + 17 + (128 - (msg.size + 17) % 128) % 128 := by
  rw [pad512_eq_append]
  simp only [ByteArray.size_append]
  change msg.size + 1 + (Array.replicate _ _).size + (natToBytesBE _ _).toArray.size = _
  rw [Array.size_replicate, List.size_toArray, natToBytesBE_length]
  omega

/-- The SHA-512-padded message has a whole number of 128-byte blocks. -/
theorem size_pad512_mod (msg : ByteArray) : (pad512 msg).size % 128 = 0 := by
  rw [size_pad512]; omega

/-- The SHA-512-padded message has `⌈(msg.size + 17) / 128⌉` blocks. -/
theorem size_pad512_div (msg : ByteArray) :
    (pad512 msg).size / 128 = (msg.size + 17 + 127) / 128 := by
  rw [size_pad512]; omega

/-- At bit level, SHA-512 padding is FIPS 180-4 padding with 1024-bit blocks and 64-bit words. -/
theorem bytesToBitsBE_pad512 (msg : ByteArray) :
    bytesToBitsBE (pad512 msg).data.toList =
      padBits 1024 64 (bytesToBitsBE msg.data.toList) := by
  rw [data_toList_pad512, padBits, length_bytesToBitsBE, Array.length_toList, ByteArray.size_data]
  have h0 : natBitsBE 8 (UInt8.toNat 0) = List.replicate 8 false := rfl
  have h128 : natBitsBE 8 (UInt8.toNat 0x80) = true :: List.replicate 7 false := rfl
  simp only [bytesToBitsBE_append, bytesToBitsBE_cons, bytesToBitsBE_replicate,
    bytesToBitsBE_natToBytesBE, h0, h128, List.flatten_replicate_replicate]
  have hk : (1024 - (8 * msg.size + 1 + 2 * 64) % 1024) % 1024 =
      7 + (128 - (msg.size + 17) % 128) % 128 * 8 := by omega
  rw [hk, List.replicate_add]
  simp only [List.append_assoc, List.cons_append]

end VCVio.Algorithms.Sha2
