/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# HMAC over an arbitrary hash function

FIPS 198-1 HMAC, parametric in the hash function `H : ByteArray → ByteArray` and its block size
`B` in bytes.

* `keyBlock H B key` is the `B`-byte key `K₀` of FIPS 198-1 steps 1–3, with the three cases of
  Foundation's Cryptol `HMAC_init`: a key of exactly `B` bytes is used as is, a longer key is
  hashed and then zero-padded, and a shorter key is zero-padded.
* `hmac H B key msg` is `H ((K₀ ⊕ opad) ++ H ((K₀ ⊕ ipad) ++ msg))`.

The SHA-2 instances are in `VCVio.Algorithms.Sha2.Hmac`.
-/

public section

namespace VCVio.Algorithms.Hmac

/-- XOR every byte of `block` with `c`. -/
@[expose] def xorByte (block : ByteArray) (c : UInt8) : ByteArray :=
  ⟨block.data.map (· ^^^ c)⟩

/-- The `B`-byte HMAC key `K₀` (FIPS 198-1 steps 1–3): a key of exactly `B` bytes is used as is,
a longer key is replaced by its hash and then zero-padded, and a shorter key is zero-padded. -/
@[expose] def keyBlock (H : ByteArray → ByteArray) (B : ℕ) (key : ByteArray) : ByteArray :=
  if key.size = B then key
  else if B < key.size then H key ++ ⟨Array.replicate (B - (H key).size) 0⟩
  else key ++ ⟨Array.replicate (B - key.size) 0⟩

/-- HMAC (FIPS 198-1) of `msg` under `key`, for the hash `H` with block size `B` bytes. -/
@[expose] def hmac (H : ByteArray → ByteArray) (B : ℕ) (key msg : ByteArray) : ByteArray :=
  let k0 := keyBlock H B key
  H (xorByte k0 0x5c ++ H (xorByte k0 0x36 ++ msg))

@[simp] theorem size_xorByte (block : ByteArray) (c : UInt8) :
    (xorByte block c).size = block.size :=
  Array.size_map ..

/-- A key of exactly `B` bytes is used as is. -/
theorem keyBlock_of_size_eq (H : ByteArray → ByteArray) {B : ℕ} {key : ByteArray}
    (h : key.size = B) : keyBlock H B key = key := by
  simp [keyBlock, h]

/-- A key longer than `B` bytes is hashed, then zero-padded to `B` bytes. -/
theorem keyBlock_of_lt_size (H : ByteArray → ByteArray) {B : ℕ} {key : ByteArray}
    (h : B < key.size) :
    keyBlock H B key = H key ++ ⟨Array.replicate (B - (H key).size) 0⟩ := by
  simp [keyBlock, h, Nat.ne_of_gt h]

/-- A key shorter than `B` bytes is zero-padded to `B` bytes. -/
theorem keyBlock_of_size_lt (H : ByteArray → ByteArray) {B : ℕ} {key : ByteArray}
    (h : key.size < B) : keyBlock H B key = key ++ ⟨Array.replicate (B - key.size) 0⟩ := by
  simp [keyBlock, Nat.ne_of_lt h, Nat.not_lt_of_gt h]

/-- `K₀` has `B` bytes whenever the hash of an over-long key fits in a block. -/
theorem size_keyBlock (H : ByteArray → ByteArray) {B : ℕ} {key : ByteArray}
    (hH : B < key.size → (H key).size ≤ B) : (keyBlock H B key).size = B := by
  rcases Nat.lt_trichotomy key.size B with h | h | h
  · rw [keyBlock_of_size_lt H h, ByteArray.size_append]
    change key.size + (Array.replicate _ _).size = B
    rw [Array.size_replicate]
    omega
  · exact (keyBlock_of_size_eq H h).symm ▸ h
  · rw [keyBlock_of_lt_size H h, ByteArray.size_append]
    change (H key).size + (Array.replicate _ _).size = B
    rw [Array.size_replicate]
    have := hH h
    omega

end VCVio.Algorithms.Hmac
