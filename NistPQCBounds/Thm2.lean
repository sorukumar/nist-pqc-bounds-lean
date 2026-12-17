/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import NistPQCBounds.Defs
public import NistPQCBounds.Thm1
import Mathlib.Tactic

namespace NistPQCBounds

open Finset

public theorem montMulDSA_abs_bound (ζ x B : ℤ) (_hB : 0 ≤ B) (hx : |x| ≤ B) :
    |montMulDSA ζ x| ≤ (|ζ| * B + 2 ^ 31 * qDSA) / 2 ^ 32 := by
  unfold montMulDSA
  have hmul := montRedDSA_mul_R (ζ * x)
  have ht := s32_bounds (ζ * x * qInvDSA)
  have hzx : |ζ * x| ≤ |ζ| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg ζ)
  have ht_abs : |s32 (ζ * x * qInvDSA)| ≤ 2 ^ 31 := by
    rw [abs_le]
    omega
  have hq : qDSA = 8380417 := rfl
  have hnum : |montRedDSA (ζ * x)| * 2 ^ 32 ≤ |ζ| * B + 2 ^ 31 * qDSA := by
    have h1 : |montRedDSA (ζ * x) * (2 ^ 32 : ℤ)| = |montRedDSA (ζ * x)| * 2 ^ 32 := by
      rw [abs_mul]; norm_num
    rw [← h1, hmul]
    calc |ζ * x - s32 (ζ * x * qInvDSA) * qDSA|
        ≤ |ζ * x| + |s32 (ζ * x * qInvDSA) * qDSA| := abs_sub _ _
      _ = |ζ * x| + |s32 (ζ * x * qInvDSA)| * qDSA := by
          rw [abs_mul (s32 _), abs_of_nonneg (a := qDSA) (by rw [hq]; norm_num)]
      _ ≤ |ζ| * B + 2 ^ 31 * qDSA := by nlinarith
  exact Int.le_ediv_of_mul_le (by norm_num) hnum

public theorem powModStep_eq (m : ℕ) (hm : 0 < m) :
    ∀ (n acc b e : ℕ), acc < m → e < 2 ^ n →
      powModStep m acc b e n = (acc * b ^ e) % m
  | 0, acc, b, e, hacc, he => by
      have he0 : e = 0 := by omega
      subst he0
      simp [powModStep, Nat.mod_eq_of_lt hacc]
  | n + 1, acc, b, e, hacc, he => by
      have he' : e / 2 < 2 ^ n := by
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        omega
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      unfold powModStep
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [powModStep_eq m hm n ((acc * b) % m) ((b * b) % m) (e / 2) (Nat.mod_lt _ hm) he']
        have hp : b ^ e = b * (b * b) ^ (e / 2) := by
          conv_lhs => rw [hdiv, hodd, pow_add, pow_one, pow_mul, sq]
          ring
        rw [hp]
        conv_lhs => rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        simp [mul_assoc]
      · simp only [hodd, ↓reduceIte]
        have heven : e % 2 = 0 := by omega
        rw [powModStep_eq m hm n acc ((b * b) % m) (e / 2) hacc he']
        have hp : b ^ e = (b * b) ^ (e / 2) := by
          conv_lhs => rw [hdiv, heven, add_zero, pow_mul, sq]
        rw [hp]
        conv_lhs => rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem bitRev8_lt (n : ℕ) : bitRev8 n < 256 := by
  unfold bitRev8
  calc ∑ i ∈ range 8, ((n / 2 ^ i) % 2) * 2 ^ (7 - i)
      ≤ ∑ i ∈ range 8, 1 * 2 ^ (7 - i) := by
        apply Finset.sum_le_sum
        intro i _
        have : (n / 2 ^ i) % 2 ≤ 1 := by omega
        exact Nat.mul_le_mul_right _ this
    _ < 256 := by decide

theorem dsaZetaMont_modEq (k : ℕ) :
    dsaZetaMont k ≡ (zetaDSA : ℤ) ^ bitRev8 k * 2 ^ 32 [ZMOD qDSA] := by
  unfold dsaZetaMont; dsimp only
  have hp : powModStep 8380417 1 zetaDSA (bitRev8 k) 8 = (1 * zetaDSA ^ bitRev8 k) % 8380417 :=
    powModStep_eq 8380417 (by decide) 8 1 zetaDSA (bitRev8 k) (by decide) (bitRev8_lt k)
  rw [hp, one_mul]
  set zNat := (zetaDSA ^ bitRev8 k % 8380417 * 2 ^ 32) % 8380417
  have hzNat : zNat = (zetaDSA ^ bitRev8 k * 2 ^ 32) % 8380417 := by
    simp [zNat, Nat.mul_mod]
  have hmod : (zNat : ℤ) ≡ (zetaDSA : ℤ) ^ bitRev8 k * 2 ^ 32 [ZMOD qDSA] := by
    rw [hzNat]
    have : (((zetaDSA ^ bitRev8 k * 2 ^ 32) % 8380417 : ℕ) : ℤ) =
        ((zetaDSA : ℤ) ^ bitRev8 k * 2 ^ 32) % qDSA := by
      unfold qDSA
      push_cast
      rfl
    rw [this]
    exact Int.mod_modEq _ _
  split_ifs
  · exact hmod
  · rw [Int.modEq_iff_dvd] at hmod ⊢
    rcases hmod with ⟨c, hc⟩
    exact ⟨c + 1, by linarith⟩

public def checkPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkPow2 f d lo && checkPow2 f d (lo + 2 ^ d)

public theorem checkPow2_true (f : ℕ → Bool) :
    ∀ (d lo : ℕ), checkPow2 f d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true
  | 0, lo, h, k, h1, h2 => by
      have hk : k = lo := by omega
      subst hk; exact h
  | d + 1, lo, h, k, h1, h2 => by
      rw [checkPow2, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      by_cases hlt : k < lo + 2 ^ d
      · exact checkPow2_true f d lo h.1 k h1 hlt
      · exact checkPow2_true f d (lo + 2 ^ d) h.2 k (by omega) (by omega)

theorem check_dsaZeta_all :
    checkPow2 (fun k => decide (|dsaZetaMont k| ≤ 4186625)) 8 0 = true := by decide

theorem check_dsaZeta_pos :
    checkPow2 (fun k => decide (k = 0 ∨ |dsaZetaMont k| ≤ 4108315)) 8 0 = true := by decide

public theorem dsaZetaMont_bound_all (k : ℕ) (hk : k < 256) : |dsaZetaMont k| ≤ 4186625 := by
  have h := checkPow2_true (fun k => decide (|dsaZetaMont k| ≤ 4186625)) 8 0 check_dsaZeta_all k
    (Nat.zero_le k) (by simpa using hk)
  exact of_decide_eq_true h

public theorem dsaZetaMont_bound_pos (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 256) :
    |dsaZetaMont k| ≤ 4108315 := by
  have h := checkPow2_true (fun k => decide (k = 0 ∨ |dsaZetaMont k| ≤ 4108315)) 8 0
    check_dsaZeta_pos k (Nat.zero_le k) (by simpa using hk2)
  rcases of_decide_eq_true h with h0 | hle
  · omega
  · exact hle

public theorem montmul_twiddle_three_quarter_bound_proof :
    (∀ (ζ x B : ℤ), 0 ≤ B → |x| ≤ B → |montMulDSA ζ x| ≤ (|ζ| * B + 2 ^ 31 * qDSA) / 2 ^ 32) ∧
    (∀ k < 256, dsaZetaMont k ≡ (zetaDSA : ℤ) ^ bitRev8 k * 2 ^ 32 [ZMOD qDSA] ∧ |dsaZetaMont k| ≤ 4186625) ∧
    (∀ k, 1 ≤ k → k < 256 → |dsaZetaMont k| ≤ 4108315) ∧
    (∀ (ζ x : ℤ), |ζ| ≤ 4190208 → -(2 ^ 31) ≤ x → x ≤ 2 ^ 31 - 1 → |montMulDSA ζ x| ≤ 6285312) ∧
    4 * (6285312 : ℤ) < 3 * qDSA ∧
    montMulDSA (-4190207) (-(2 ^ 31)) = 6285312 := by
  refine ⟨montMulDSA_abs_bound, ?_, dsaZetaMont_bound_pos, ?_, by decide, by decide⟩
  · intro k hk
    exact ⟨dsaZetaMont_modEq k, dsaZetaMont_bound_all k hk⟩
  · intro ζ x hζ hx1 hx2
    have hx : |x| ≤ 2 ^ 31 := by rw [abs_le]; omega
    have hb := montMulDSA_abs_bound ζ x (2 ^ 31) (by norm_num) hx
    have hq : qDSA = 8380417 := rfl
    have hstep : (|ζ| * 2 ^ 31 + 2 ^ 31 * qDSA) / 2 ^ 32 ≤ 6285312 := by
      have hnum : |ζ| * 2 ^ 31 + 2 ^ 31 * qDSA ≤ 6285312 * 2 ^ 32 + (2 ^ 32 - 1) := by
        rw [hq]; nlinarith
      omega
    exact le_trans hb hstep

end NistPQCBounds
