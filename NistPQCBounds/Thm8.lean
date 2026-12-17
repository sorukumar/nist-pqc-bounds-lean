/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import NistPQCBounds.Defs
import Mathlib.Tactic

namespace NistPQCBounds

theorem compress1_rat_floor_eq (z : ℤ) (hz0 : 0 ≤ z) (hzq : z < qKEM) :
    (compressKEM 1 z : ℤ) = ((2 * (z : ℚ) / (qKEM : ℚ) + 1 / 2).floor) % 2 := by
  have hq : qKEM = 3329 := rfl
  rw [hq] at hzq ⊢
  unfold compressKEM
  rw [hq]
  have hzmod : z % 3329 = z := Int.emod_eq_of_lt hz0 hzq
  rw [hzmod]
  set k : ℤ := (2 ^ 1 * z + 1664) / 3329
  have hfl : (2 * (z : ℚ) / ((3329 : ℤ) : ℚ) + 1 / 2).floor = k := by
    change ⌊2 * (z : ℚ) / ((3329 : ℤ) : ℚ) + 1 / 2⌋ = k
    rw [Int.floor_eq_iff]
    have hlo : k * 3329 ≤ 2 * z + 1664 := by
      have hk' : k = (2 * z + 1664) / 3329 := by simp [k]
      omega
    have hhi : 2 * z + 1664 ≤ (k + 1) * 3329 - 1 := by
      have hk' : k = (2 * z + 1664) / 3329 := by simp [k]
      omega
    have hloQ : (k : ℚ) * 3329 ≤ 2 * (z : ℚ) + 1664 := by exact_mod_cast hlo
    have hhiQ : 2 * (z : ℚ) + 1664 ≤ ((k : ℚ) + 1) * 3329 - 1 := by exact_mod_cast hhi
    push_cast
    constructor <;> linarith
  rw [hfl]
  have hnn : 0 ≤ k % (2 ^ 1 : ℤ) := Int.emod_nonneg k (by norm_num)
  have htonat : ((k % (2 ^ 1 : ℤ)).toNat : ℤ) = k % (2 ^ 1 : ℤ) := Int.toNat_of_nonneg hnn
  simpa using htonat

theorem compress1_m0_iff (e : ℤ) (he : |e| ≤ 1664) :
    compressKEM 1 (decompressKEM 1 0 + e) ≠ 0 ↔ e ≥ 833 ∨ e ≤ -833 := by
  have hd : decompressKEM 1 0 = 0 := by decide
  rw [hd, zero_add]
  unfold compressKEM
  have hq : qKEM = 3329 := rfl
  rw [hq]
  rw [abs_le] at he
  by_cases he0 : 0 ≤ e
  · have hmod : e % 3329 = e := Int.emod_eq_of_lt he0 (by omega)
    rw [hmod]
    have h2 : (2 ^ 1 : ℤ) = 2 := rfl
    rw [h2]
    constructor <;> intro h <;> omega
  · have hmod : e % 3329 = e + 3329 := by
      have := Int.add_emod_right e 3329
      rw [← this]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have h2 : (2 ^ 1 : ℤ) = 2 := rfl
    rw [h2]
    constructor <;> intro h <;> omega

theorem compress1_m1_iff (e : ℤ) (he : |e| ≤ 1664) :
    compressKEM 1 (decompressKEM 1 1 + e) ≠ 1 ↔ e ≥ 832 ∨ e ≤ -833 := by
  have hd : decompressKEM 1 1 = 1665 := by decide
  rw [hd]
  unfold compressKEM
  have hq : qKEM = 3329 := rfl
  rw [hq]
  rw [abs_le] at he
  by_cases htop : e = 1664
  · subst htop; decide
  · have hmod : (1665 + e) % 3329 = 1665 + e := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have h2 : (2 ^ 1 : ℤ) = 2 := rfl
    rw [h2]
    constructor
    · intro h; omega
    · rintro (h | h) <;> omega

public theorem mlkem_compress1_asymmetric_failure_threshold_proof :
    decompressKEM 1 0 = 0 ∧ decompressKEM 1 1 = 1665 ∧
    (∀ z : ℤ, 0 ≤ z → z < qKEM → (compressKEM 1 z : ℤ) = ((2 * (z : ℚ) / (qKEM : ℚ) + 1 / 2).floor) % 2) ∧
    (∀ e : ℤ, |e| ≤ 1664 → (compressKEM 1 (decompressKEM 1 0 + e) ≠ 0 ↔ e ≥ 833 ∨ e ≤ -833)) ∧
    (∀ e : ℤ, |e| ≤ 1664 → (compressKEM 1 (decompressKEM 1 1 + e) ≠ 1 ↔ e ≥ 832 ∨ e ≤ -833)) ∧
    (compressKEM 1 (decompressKEM 1 1 + 832) = 0 ∧
      compressKEM 1 (decompressKEM 1 1 + (-832)) = 1 ∧
      compressKEM 1 (decompressKEM 1 0 + 832) = 0) ∧
    (∀ m : ℕ, (m = 0 ∨ m = 1) → ∀ e : ℤ, |e| ≤ 1664 →
      (compressKEM 1 (decompressKEM 1 m + e) ≠ m → |e| ≥ 832) ∧
      (|e| ≤ 831 → compressKEM 1 (decompressKEM 1 m + e) = m)) := by
  refine ⟨by decide, by decide, compress1_rat_floor_eq, compress1_m0_iff, compress1_m1_iff,
    ⟨by decide, by decide, by decide⟩, ?_⟩
  intro m hm e he
  rcases hm with rfl | rfl
  · have hiff := compress1_m0_iff e he
    constructor
    · intro hne
      have h := hiff.mp hne
      rcases h with h | h
      · exact le_trans (by omega) (le_abs_self e)
      · exact le_trans (by omega) (neg_le_abs e)
    · intro hle
      by_contra hne
      have h := hiff.mp hne
      rw [abs_le] at hle
      omega
  · have hiff := compress1_m1_iff e he
    constructor
    · intro hne
      have h := hiff.mp hne
      rcases h with h | h
      · exact le_trans (by omega) (le_abs_self e)
      · exact le_trans (by omega) (neg_le_abs e)
    · intro hle
      by_contra hne
      have h := hiff.mp hne
      rw [abs_le] at hle
      omega

end NistPQCBounds
