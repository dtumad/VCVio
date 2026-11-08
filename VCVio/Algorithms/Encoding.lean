/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny, Alexander Hicks
-/

module

public import Mathlib.Data.UInt

/-!
# Shared byte encodings

Fixed-width big-endian encoding of natural numbers, as bytes (`natToBytesBE`) and as bits
(`natBitsBE`). Values wider than the requested width retain their least significant bytes or
bits. `bytesToBitsBE` flattens a byte string into its bits, most significant bit of each byte
first, which is how a sequence of bytes `[n][8]` joins into `[8 * n]` in Cryptol;
`bytesToBitsBE_natToBytesBE` relates the two encodings.
-/

public section

namespace VCVio.Algorithms.Encoding

/-- Encode a natural number in exactly `width` bytes, most significant byte first. -/
@[expose] def natToBytesBE (x width : ℕ) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofNat (x / 256 ^ (width - 1 - i) % 256))

@[simp] theorem natToBytesBE_length (x width : ℕ) :
    (natToBytesBE x width).length = width := by
  simp [natToBytesBE]

/-- Encoding in one more byte prepends the next more significant byte. -/
theorem natToBytesBE_succ (x width : ℕ) :
    natToBytesBE x (width + 1) = UInt8.ofNat (x / 256 ^ width % 256) :: natToBytesBE x width := by
  simp only [natToBytesBE, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.sub_zero, Nat.add_sub_cancel, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  rw [Nat.sub_sub, Nat.add_comm 1 i]
  rfl

/-- The encoding keeps only the `width` least significant bytes. -/
@[simp] theorem natToBytesBE_mod_pow (x width : ℕ) :
    natToBytesBE (x % 256 ^ width) width = natToBytesBE x width := by
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have hw : 256 ^ width = 256 ^ (width - 1 - i) * 256 ^ (i + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hw, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 256 (Nat.succ_pos i) : 256 ^ 1 ∣ _)]

/-! ## Bits -/

/-- The `width` least significant bits of `x`, most significant first. -/
@[expose] def natBitsBE : ℕ → ℕ → List Bool
  | 0, _ => []
  | width + 1, x => x.testBit width :: natBitsBE width x

@[simp] theorem natBitsBE_zero (x : ℕ) : natBitsBE 0 x = [] := rfl

theorem natBitsBE_succ (width x : ℕ) :
    natBitsBE (width + 1) x = x.testBit width :: natBitsBE width x := rfl

@[simp] theorem length_natBitsBE (width x : ℕ) : (natBitsBE width x).length = width := by
  induction width with
  | zero => rfl
  | succ width ih => simp [natBitsBE_succ, ih]

/-- Splitting the width splits the bits into the high part and the low part. -/
theorem natBitsBE_add (a b x : ℕ) :
    natBitsBE (a + b) x = natBitsBE a (x >>> b) ++ natBitsBE b x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.add_right_comm, natBitsBE_succ, ih, natBitsBE_succ, Nat.testBit_shiftRight,
      Nat.add_comm b a, List.cons_append]

/-- Numbers with the same low `width` bits have the same encoding. -/
theorem natBitsBE_congr {width x y : ℕ} (h : ∀ i < width, x.testBit i = y.testBit i) :
    natBitsBE width x = natBitsBE width y := by
  induction width with
  | zero => rfl
  | succ width ih =>
    rw [natBitsBE_succ, natBitsBE_succ, h width (by omega), ih fun i hi => h i (by omega)]

@[simp] theorem natBitsBE_mod_two_pow (width x : ℕ) :
    natBitsBE width (x % 2 ^ width) = natBitsBE width x :=
  natBitsBE_congr fun i hi => by simp [Nat.testBit_mod_two_pow, hi]

@[simp] theorem natBitsBE_zero_right (width : ℕ) :
    natBitsBE width 0 = List.replicate width false := by
  induction width with
  | zero => rfl
  | succ width ih => simp [natBitsBE_succ, ih, List.replicate_succ]

/-- The bits of a byte string, each byte most significant bit first. -/
@[expose] def bytesToBitsBE (bytes : List UInt8) : List Bool :=
  bytes.flatMap fun b => natBitsBE 8 b.toNat

@[simp] theorem bytesToBitsBE_nil : bytesToBitsBE [] = [] := rfl

@[simp] theorem bytesToBitsBE_cons (b : UInt8) (bytes : List UInt8) :
    bytesToBitsBE (b :: bytes) = natBitsBE 8 b.toNat ++ bytesToBitsBE bytes := rfl

@[simp] theorem bytesToBitsBE_append (a b : List UInt8) :
    bytesToBitsBE (a ++ b) = bytesToBitsBE a ++ bytesToBitsBE b := by
  simp [bytesToBitsBE]

@[simp] theorem length_bytesToBitsBE (bytes : List UInt8) :
    (bytesToBitsBE bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons b bytes ih => simp [ih, Nat.mul_succ, Nat.add_comm]

@[simp] theorem bytesToBitsBE_replicate (n : ℕ) (b : UInt8) :
    bytesToBitsBE (List.replicate n b) = (List.replicate n (natBitsBE 8 b.toNat)).flatten := by
  simp [bytesToBitsBE, List.flatMap_replicate]

/-- The big-endian bytes of `x`, flattened to bits, are the big-endian bits of `x`. -/
theorem bytesToBitsBE_natToBytesBE (x width : ℕ) :
    bytesToBitsBE (natToBytesBE x width) = natBitsBE (8 * width) x := by
  induction width with
  | zero => simp [natToBytesBE]
  | succ width ih =>
    rw [natToBytesBE_succ, bytesToBitsBE_cons, ih, Nat.mul_succ, Nat.add_comm, natBitsBE_add]
    congr 1
    rw [UInt8.toNat_ofNat', Nat.mod_mod, ← natBitsBE_mod_two_pow 8 (x >>> (8 * width)),
      Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    rfl

end VCVio.Algorithms.Encoding
