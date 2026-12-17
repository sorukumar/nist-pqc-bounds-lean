/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import NistPQCBounds.Defs
import Mathlib.Tactic

namespace NistPQCBounds

public theorem s32_bounds (x : ℤ) : -(2 ^ 31 : ℤ) ≤ s32 x ∧ s32 x ≤ 2 ^ 31 - 1 := by
  unfold s32; dsimp only
  have h1 : 0 ≤ x % (2 ^ 32 : ℤ) := Int.emod_nonneg x (by norm_num)
  have h2 : x % (2 ^ 32 : ℤ) < 2 ^ 32 := Int.emod_lt_of_pos x (by norm_num)
  split_ifs <;> omega

public theorem s32_eq_self (x : ℤ) (h1 : -(2 ^ 31 : ℤ) ≤ x) (h2 : x ≤ 2 ^ 31 - 1) : s32 x = x := by
  unfold s32; dsimp only
  by_cases hx : 0 ≤ x
  · have hmod : x % (2 ^ 32 : ℤ) = x := Int.emod_eq_of_lt hx (by omega)
    rw [hmod]
    split_ifs <;> omega
  · have hmod : x % (2 ^ 32 : ℤ) = x + 2 ^ 32 := by
      have := Int.add_emod_right x (2 ^ 32 : ℤ)
      rw [← this]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    split_ifs <;> omega

public theorem s32_modEq (x : ℤ) : s32 x ≡ x [ZMOD (2 ^ 32 : ℤ)] := by
  unfold s32; dsimp only
  split_ifs
  · exact Int.mod_modEq x (2 ^ 32 : ℤ)
  · rw [Int.modEq_iff_dvd]
    have h := Int.modEq_iff_dvd.mp (Int.mod_modEq x (2 ^ 32 : ℤ))
    rcases h with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    linarith

public theorem montRedDSA_dvd (a : ℤ) : (2 ^ 32 : ℤ) ∣ (a - s32 (a * qInvDSA) * qDSA) := by
  have h1 : s32 (a * qInvDSA) ≡ a * qInvDSA [ZMOD (2 ^ 32 : ℤ)] := s32_modEq (a * qInvDSA)
  have h2 : qInvDSA * qDSA ≡ 1 [ZMOD (2 ^ 32 : ℤ)] := by decide
  have h3 : s32 (a * qInvDSA) * qDSA ≡ a * (qInvDSA * qDSA) [ZMOD (2 ^ 32 : ℤ)] := by
    have := h1.mul_right qDSA
    simpa [mul_assoc] using this
  have h4 : a * (qInvDSA * qDSA) ≡ a [ZMOD (2 ^ 32 : ℤ)] := by
    simpa [mul_one] using h2.mul_left a
  exact Int.modEq_iff_dvd.mp (h3.trans h4)

public theorem montRedDSA_mul_R (a : ℤ) :
    montRedDSA a * (2 ^ 32 : ℤ) = a - s32 (a * qInvDSA) * qDSA := by
  unfold montRedDSA
  exact Int.ediv_mul_cancel (montRedDSA_dvd a)

public theorem montRedDSAUnsigned_dvd (a : ℤ) :
    (2 ^ 32 : ℤ) ∣ (a - ((a * qInvDSA) % (2 ^ 32 : ℤ)) * qDSA) := by
  have h1 : (a * qInvDSA) % (2 ^ 32 : ℤ) ≡ a * qInvDSA [ZMOD (2 ^ 32 : ℤ)] :=
    Int.mod_modEq (a * qInvDSA) (2 ^ 32 : ℤ)
  have h2 : qInvDSA * qDSA ≡ 1 [ZMOD (2 ^ 32 : ℤ)] := by decide
  have h3 : ((a * qInvDSA) % (2 ^ 32 : ℤ)) * qDSA ≡ a * (qInvDSA * qDSA) [ZMOD (2 ^ 32 : ℤ)] := by
    simpa [mul_assoc] using h1.mul_right qDSA
  have h4 : a * (qInvDSA * qDSA) ≡ a [ZMOD (2 ^ 32 : ℤ)] := by
    simpa [mul_one] using h2.mul_left a
  exact Int.modEq_iff_dvd.mp (h3.trans h4)

public theorem montRedDSAUnsigned_mul_R (a : ℤ) :
    montRedDSAUnsigned a * (2 ^ 32 : ℤ) = a - ((a * qInvDSA) % (2 ^ 32 : ℤ)) * qDSA := by
  unfold montRedDSAUnsigned
  exact Int.ediv_mul_cancel (montRedDSAUnsigned_dvd a)

public theorem montgomery_reduce_dsa_exact_bounds_proof :
    (qDSA * qInvDSA) % (2 ^ 32 : ℤ) = 1 ∧
    (∀ a : ℤ, montRedDSA a * 2 ^ 32 ≡ a [ZMOD qDSA]) ∧
    (∀ a : ℤ, |a| < 2 ^ 31 * qDSA → |montRedDSA a| ≤ qDSA - 1) ∧
    (montRedDSA (2 ^ 31 * qDSA - 2 ^ 32) = qDSA - 1 ∧ |2 ^ 31 * qDSA - 2 ^ 32| < 2 ^ 31 * qDSA) ∧
    montRedDSA (2 ^ 31 * qDSA) = qDSA ∧
    (∀ a : ℤ, |a| ≤ 2 ^ 31 * qDSA →
      montRedDSAUnsigned a * 2 ^ 32 ≡ a [ZMOD qDSA] ∧
      -(12570625 : ℤ) ≤ montRedDSAUnsigned a ∧ montRedDSAUnsigned a ≤ 4190208) ∧
    montRedDSAUnsigned (-17996806331817985) = -12570625 ∧
    montRedDSAUnsigned 17996806323437568 = 4190208 := by
  refine ⟨by decide, ?_, ?_, ?_, by decide, ?_, by decide, by decide⟩
  · intro a
    rw [Int.modEq_iff_dvd]
    refine ⟨s32 (a * qInvDSA), ?_⟩
    have h := montRedDSA_mul_R a
    linarith
  · intro a ha
    have hmul := montRedDSA_mul_R a
    have ht := s32_bounds (a * qInvDSA)
    have hq : qDSA = 8380417 := rfl
    rw [abs_lt] at ha
    rw [abs_le]
    constructor <;> nlinarith
  · exact ⟨by decide, by decide⟩
  · intro a ha
    have hmul := montRedDSAUnsigned_mul_R a
    have ht1 : 0 ≤ (a * qInvDSA) % (2 ^ 32 : ℤ) := Int.emod_nonneg _ (by norm_num)
    have ht2 : (a * qInvDSA) % (2 ^ 32 : ℤ) < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
    have hq : qDSA = 8380417 := rfl
    rw [abs_le] at ha
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨(a * qInvDSA) % (2 ^ 32 : ℤ), by linarith⟩
    · nlinarith
    · nlinarith

end NistPQCBounds
