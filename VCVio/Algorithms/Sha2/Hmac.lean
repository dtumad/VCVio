/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.Algorithms.Hmac
public import VCVio.Algorithms.Sha2
import ToMathlib.Data.ByteArray

/-!
# HMAC-SHA-256 and HMAC-SHA-512 as instances of generic HMAC

`hmacSha256` and `hmacSha512` build their padded keys and XOR masks with imperative loops. This
file identifies them with the hash-parametric `Hmac.hmac`, so properties of HMAC can be proved
once for an arbitrary hash and then transferred.

* `xorConst_eq_xorByte`: the masking loop is a bytewise map.
* `hmacKey0_eq_keyBlock`: the SHA-256 key block is `Hmac.keyBlock sha256 64`, split by
  `hmacKey0_of_size_eq`, `hmacKey0_of_lt_size` and `hmacKey0_of_size_lt` into the three cases of
  Foundation's `HMAC_init`.
* `hmacSha256_eq_hmac`: `hmacSha256 = Hmac.hmac sha256 64`.
* `hmacSha512_eq_hmac`: `hmacSha512 = Hmac.hmac sha512 128`.
-/

public section

namespace VCVio.Algorithms.Sha2

open Hmac

/-- Pushing `f i` for each `i < n` appends the bytes `f 0, …, f (n - 1)`. -/
private theorem foldl_range_push (f : ℕ → UInt8) (n : ℕ) (b : ByteArray) :
    (List.range n).foldl (fun out i => out.push (f i)) b =
      b ++ ⟨((List.range n).map f).toArray⟩ := by
  induction n generalizing b with
  | zero => ext1; simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    ext1
    simp

/-- The masking loop of `hmacSha256` XORs every byte with the constant. -/
theorem xorConst_eq_xorByte (block : ByteArray) (c : UInt8) :
    xorConst block c = xorByte block c := by
  simp only [xorConst, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, pure_bind, Id.run_pure, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, ← List.range_eq_range', foldl_range_push, ByteArray.empty_append]
  ext1
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < block.size
  · simp [xorByte, hi, ByteArray.getElem_eq_getElem_data]
  · simp [xorByte, hi]

/-! ## HMAC-SHA-256 -/

/-- The SHA-256 key block, with its padding loop as one append. -/
private theorem hmacKey0_eq_append (key : ByteArray) :
    hmacKey0 key = (if 64 < key.size then sha256 key else key) ++
      ⟨Array.replicate (64 - (if 64 < key.size then sha256 key else key).size) 0⟩ := by
  simp only [hmacKey0, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, pure_bind, Id.run_pure, ByteArray.foldl_push_eq_append,
    List.length_range', Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, gt_iff_lt]

/-- The SHA-256 key block is the generic HMAC key block for SHA-256 and 64-byte blocks. -/
theorem hmacKey0_eq_keyBlock (key : ByteArray) : hmacKey0 key = keyBlock sha256 64 key := by
  rw [hmacKey0_eq_append]
  rcases Nat.lt_trichotomy key.size 64 with h | h | h
  · rw [keyBlock_of_size_lt _ h, ite_eq_right (by omega)]
  · rw [keyBlock_of_size_eq _ h, ite_eq_right (by omega), h]
    ext1
    simp
  · rw [keyBlock_of_lt_size _ h, ite_eq_left h]

/-- A 64-byte key is the SHA-256 key block itself. -/
theorem hmacKey0_of_size_eq {key : ByteArray} (h : key.size = 64) : hmacKey0 key = key := by
  rw [hmacKey0_eq_keyBlock, keyBlock_of_size_eq _ h]

/-- A key longer than 64 bytes is replaced by its SHA-256 digest followed by 32 zero bytes. -/
theorem hmacKey0_of_lt_size {key : ByteArray} (h : 64 < key.size) :
    hmacKey0 key = sha256 key ++ ⟨Array.replicate 32 0⟩ := by
  rw [hmacKey0_eq_keyBlock, keyBlock_of_lt_size _ h, sha256_size]

/-- A key shorter than 64 bytes is zero-padded to 64 bytes. -/
theorem hmacKey0_of_size_lt {key : ByteArray} (h : key.size < 64) :
    hmacKey0 key = key ++ ⟨Array.replicate (64 - key.size) 0⟩ := by
  rw [hmacKey0_eq_keyBlock, keyBlock_of_size_lt _ h]

/-- HMAC-SHA-256 is generic HMAC instantiated with SHA-256 and 64-byte blocks. -/
theorem hmacSha256_eq_hmac (key msg : ByteArray) : hmacSha256 key msg = hmac sha256 64 key msg := by
  simp only [hmacSha256, hmac, hmacKey0_eq_keyBlock, xorConst_eq_xorByte]

/-! ## HMAC-SHA-512 -/

/-- The SHA-512 key block, with its padding loop as one append. -/
private theorem hmacKey0Sha512_eq_append (key : ByteArray) :
    hmacKey0Sha512 key = (if 128 < key.size then sha512 key else key) ++
      ⟨Array.replicate (128 - (if 128 < key.size then sha512 key else key).size) 0⟩ := by
  simp only [hmacKey0Sha512, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, pure_bind, Id.run_pure,
    ByteArray.foldl_push_eq_append, List.length_range', Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, gt_iff_lt]

/-- The SHA-512 key block is the generic HMAC key block for SHA-512 and 128-byte blocks. -/
theorem hmacKey0Sha512_eq_keyBlock (key : ByteArray) :
    hmacKey0Sha512 key = keyBlock sha512 128 key := by
  rw [hmacKey0Sha512_eq_append]
  rcases Nat.lt_trichotomy key.size 128 with h | h | h
  · rw [keyBlock_of_size_lt _ h, ite_eq_right (by omega)]
  · rw [keyBlock_of_size_eq _ h, ite_eq_right (by omega), h]
    ext1
    simp
  · rw [keyBlock_of_lt_size _ h, ite_eq_left h]

/-- HMAC-SHA-512 is generic HMAC instantiated with SHA-512 and 128-byte blocks. -/
theorem hmacSha512_eq_hmac (key msg : ByteArray) :
    hmacSha512 key msg = hmac sha512 128 key msg := by
  simp only [hmacSha512, hmac, hmacKey0Sha512_eq_keyBlock, xorConst_eq_xorByte]

end VCVio.Algorithms.Sha2
