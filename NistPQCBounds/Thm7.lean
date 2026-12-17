/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import NistPQCBounds.Defs
import Mathlib.Tactic

namespace NistPQCBounds

theorem modPm_spec (x γ₂ : ℤ) (hγ : 1 ≤ γ₂) :
    -γ₂ < modPm x (2 * γ₂) ∧ modPm x (2 * γ₂) ≤ γ₂ ∧
    (2 * γ₂) ∣ (x - modPm x (2 * γ₂)) := by
  unfold modPm; dsimp only
  have hα : 0 < 2 * γ₂ := by omega
  have h1 : 0 ≤ x % (2 * γ₂) := Int.emod_nonneg x (by omega)
  have h2 : x % (2 * γ₂) < 2 * γ₂ := Int.emod_lt_of_pos x hα
  have hdiv : (2 * γ₂) ∣ (x - x % (2 * γ₂)) :=
    Int.modEq_iff_dvd.mp (Int.mod_modEq x (2 * γ₂))
  split_ifs with h
  · exact ⟨by omega, by omega, hdiv⟩
  · refine ⟨by omega, by omega, ?_⟩
    rcases hdiv with ⟨k, hk⟩
    exact ⟨k + 1, by linarith⟩

theorem modPm_eq_of_bounds (k s γ₂ : ℤ) (hγ : 1 ≤ γ₂) (hs1 : -γ₂ < s) (hs2 : s ≤ γ₂) :
    modPm (k * (2 * γ₂) + s) (2 * γ₂) = s := by
  unfold modPm; dsimp only
  have hmod : (k * (2 * γ₂) + s) % (2 * γ₂) = s % (2 * γ₂) := by
    rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod]
  rw [hmod]
  by_cases hs0 : 0 ≤ s
  · rw [Int.emod_eq_of_lt hs0 (by omega)]
    split_ifs <;> omega
  · have hsm : s % (2 * γ₂) = s + 2 * γ₂ := by
      have := Int.add_emod_right s (2 * γ₂)
      rw [← this]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hsm]
    split_ifs <;> omega

theorem decompose_modEq_arg (q γ₂ r₁ r₂ : ℤ) (h : r₁ ≡ r₂ [ZMOD q]) :
    decompose q γ₂ r₁ = decompose q γ₂ r₂ := by
  unfold decompose
  rw [show r₁ % q = r₂ % q from h]

theorem neg_one_emod (m : ℤ) (hm : 2 ≤ m) : (-1 : ℤ) % m = m - 1 := by
  have := Int.add_emod_right (-1 : ℤ) m
  rw [← this, Int.emod_eq_of_lt (by omega) (by omega)]
  ring

theorem decompose_spec_detailed (q γ₂ m : ℤ) (hγ : 1 ≤ γ₂) (hm : 2 ≤ m)
    (hq : q = 2 * m * γ₂ + 1) (r : ℤ) :
    let d := decompose q γ₂ r
    r ≡ d.1 * (2 * γ₂) + d.2 [ZMOD q] ∧
    0 ≤ d.1 ∧ d.1 < m ∧
    -γ₂ ≤ d.2 ∧ d.2 ≤ γ₂ ∧
    (d.1 ≠ 0 → -γ₂ < d.2) ∧
    (d.2 = -γ₂ → d.1 = 0) := by
  unfold decompose; dsimp only
  have hqpos : 0 < q := by nlinarith
  set rPlus := r % q
  have hr1 : 0 ≤ rPlus := Int.emod_nonneg r (by omega)
  have hr2 : rPlus < q := Int.emod_lt_of_pos r hqpos
  have hrmod : rPlus ≡ r [ZMOD q] := Int.mod_modEq r q
  obtain ⟨hr0_lo, hr0_hi, ⟨k, hk⟩⟩ := modPm_spec rPlus γ₂ hγ
  have hk_eq : rPlus - modPm rPlus (2 * γ₂) = 2 * γ₂ * k := hk
  have hk_ge0 : 0 ≤ k := by nlinarith
  have hk_lem : k ≤ m := by nlinarith
  by_cases hwrap : rPlus - modPm rPlus (2 * γ₂) = q - 1
  · simp only [hwrap, ↓reduceIte]
    have hrm : rPlus = q - 1 + modPm rPlus (2 * γ₂) := by omega
    have hr0_le0 : modPm rPlus (2 * γ₂) ≤ 0 := by omega
    refine ⟨?_, by omega, by omega, by omega, by omega, by omega, fun _ => trivial⟩
    have h1 : 0 * (2 * γ₂) + (modPm rPlus (2 * γ₂) - 1) ≡ rPlus [ZMOD q] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by linarith⟩
    exact (h1.trans hrmod).symm
  · simp only [hwrap, ↓reduceIte]
    have hk_ltm : k < m := by
      by_contra hge
      have hkm : k = m := by omega
      apply hwrap
      rw [hk_eq, hkm, hq]; ring
    have hdiv : (rPlus - modPm rPlus (2 * γ₂)) / (2 * γ₂) = k := by
      rw [hk_eq, Int.mul_ediv_cancel_left k (by omega)]
    rw [hdiv]
    refine ⟨?_, hk_ge0, hk_ltm, by omega, hr0_hi, fun _ => hr0_lo, fun h => by omega⟩
    have hsum : k * (2 * γ₂) + modPm rPlus (2 * γ₂) = rPlus := by linarith
    rw [hsum]
    exact hrmod.symm

theorem highBits_of_rep_zero (q γ₂ m : ℤ) (hγ : 1 ≤ γ₂) (hm : 2 ≤ m)
    (hq : q = 2 * m * γ₂ + 1) (r s : ℤ) (hmod : r ≡ s [ZMOD q])
    (hs1 : -γ₂ ≤ s) (hs2 : s ≤ γ₂) :
    highBits q γ₂ r = 0 := by
  unfold highBits
  rw [decompose_modEq_arg q γ₂ r s hmod]
  unfold decompose; dsimp only
  by_cases hs0 : 0 ≤ s
  · have hsm : s % q = s := Int.emod_eq_of_lt hs0 (by nlinarith)
    rw [hsm]
    have hm0 : modPm s (2 * γ₂) = s := by
      have := modPm_eq_of_bounds 0 s γ₂ hγ (by omega) hs2
      simpa using this
    rw [hm0, sub_self]
    have hne : (0 : ℤ) ≠ q - 1 := by nlinarith
    simp [hne]
  · have hsm : s % q = s + q := by
      have := Int.add_emod_right s q
      rw [← this]
      exact Int.emod_eq_of_lt (by nlinarith) (by nlinarith)
    rw [hsm]
    have heq : s + q = m * (2 * γ₂) + (s + 1) := by rw [hq]; ring
    have hm1 : modPm (s + q) (2 * γ₂) = s + 1 := by
      rw [heq]
      exact modPm_eq_of_bounds m (s + 1) γ₂ hγ (by omega) (by omega)
    rw [hm1]
    have hwrap : s + q - (s + 1) = q - 1 := by ring
    simp [hwrap]

theorem highBits_of_rep_pos (q γ₂ m : ℤ) (hγ : 1 ≤ γ₂) (_hm : 2 ≤ m)
    (hq : q = 2 * m * γ₂ + 1) (r k s : ℤ) (hmod : r ≡ k * (2 * γ₂) + s [ZMOD q])
    (hk1 : 1 ≤ k) (hk2 : k < m) (hs1 : -γ₂ < s) (hs2 : s ≤ γ₂) :
    highBits q γ₂ r = k := by
  unfold highBits
  rw [decompose_modEq_arg q γ₂ r (k * (2 * γ₂) + s) hmod]
  unfold decompose; dsimp only
  have hlo : 0 ≤ k * (2 * γ₂) + s := by nlinarith
  have hhi : k * (2 * γ₂) + s < q := by nlinarith
  rw [Int.emod_eq_of_lt hlo hhi]
  rw [modPm_eq_of_bounds k s γ₂ hγ hs1 hs2]
  have hsub : k * (2 * γ₂) + s - s = k * (2 * γ₂) := by ring
  rw [hsub]
  have hne : k * (2 * γ₂) ≠ q - 1 := by nlinarith
  simp only [hne, ↓reduceIte]
  exact Int.mul_ediv_cancel k (by omega)

theorem useHint_makeHint_lossless (q γ₂ m : ℤ) (hγ : 1 ≤ γ₂) (hm : 2 ≤ m)
    (hq : q = 2 * m * γ₂ + 1) (r z : ℤ) (hz : |z| ≤ γ₂) :
    useHint q γ₂ (makeHint q γ₂ z r) r = highBits q γ₂ (r + z) := by
  rw [abs_le] at hz
  obtain ⟨hmod, hr1_lo, hr1_hi, hr0_lo, hr0_hi, hne0, _⟩ :=
    decompose_spec_detailed q γ₂ m hγ hm hq r
  set r1 := (decompose q γ₂ r).1 with hr1_def
  set r0 := (decompose q γ₂ r).2 with hr0_def
  have hrz_mod : r + z ≡ r1 * (2 * γ₂) + (r0 + z) [ZMOD q] := by
    simpa [add_assoc] using hmod.add_right z
  have hm_eq : (q - 1) / (2 * γ₂) = m := by
    have : q - 1 = m * (2 * γ₂) := by rw [hq]; ring
    rw [this, Int.mul_ediv_cancel m (by omega)]
  have h_same : highBits q γ₂ (r + z) = r1 →
      useHint q γ₂ (makeHint q γ₂ z r) r = highBits q γ₂ (r + z) := by
    intro h
    unfold useHint makeHint
    dsimp only
    rw [h]
    change (if decide (r1 ≠ r1) then _ else r1) = r1
    simp
  by_cases hr0_pos : 0 < r0
  · by_cases hstay : r0 + z ≤ γ₂
    · apply h_same
      by_cases hr1_zero : r1 = 0
      · rw [hr1_zero]
        apply highBits_of_rep_zero q γ₂ m hγ hm hq (r + z) (r0 + z)
        · simpa [hr1_zero] using hrz_mod
        · omega
        · omega
      · exact highBits_of_rep_pos q γ₂ m hγ hm hq (r + z) r1 (r0 + z) hrz_mod
          (by omega) hr1_hi (by omega) hstay
    · have hnext : highBits q γ₂ (r + z) = (r1 + 1) % m := by
        by_cases hlast : r1 = m - 1
        · have hmodm : (r1 + 1) % m = 0 := by rw [hlast]; simp
          rw [hmodm]
          have hrep : r + z ≡ (r0 + z - 2 * γ₂ - 1) [ZMOD q] := by
            refine hrz_mod.trans ?_
            rw [Int.modEq_iff_dvd]
            refine ⟨-1, ?_⟩
            rw [hlast, hq]; ring
          exact highBits_of_rep_zero q γ₂ m hγ hm hq (r + z) (r0 + z - 2 * γ₂ - 1) hrep
            (by omega) (by omega)
        · have hmodm : (r1 + 1) % m = r1 + 1 := Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmodm]
          have hrep : r + z ≡ (r1 + 1) * (2 * γ₂) + (r0 + z - 2 * γ₂) [ZMOD q] := by
            have : r1 * (2 * γ₂) + (r0 + z) = (r1 + 1) * (2 * γ₂) + (r0 + z - 2 * γ₂) := by ring
            rwa [← this]
          exact highBits_of_rep_pos q γ₂ m hγ hm hq (r + z) (r1 + 1) (r0 + z - 2 * γ₂) hrep
            (by omega) (by omega) (by omega) (by omega)
      have hdiff : r1 ≠ (r1 + 1) % m := by
        by_cases hlast : r1 = m - 1
        · rw [hlast]; simp; omega
        · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      unfold useHint makeHint
      dsimp only
      rw [hm_eq, hnext]
      change (if decide (r1 ≠ (r1 + 1) % m) then (if 0 < r0 then (r1 + 1) % m else (r1 - 1) % m) else r1) = (r1 + 1) % m
      simp [hdiff, hr0_pos]
  · by_cases hr1_zero : r1 = 0
    · by_cases hstay : -γ₂ ≤ r0 + z
      · apply h_same
        rw [hr1_zero]
        apply highBits_of_rep_zero q γ₂ m hγ hm hq (r + z) (r0 + z)
        · simpa [hr1_zero] using hrz_mod
        · exact hstay
        · omega
      · have hprev : highBits q γ₂ (r + z) = (0 - 1) % m := by
          have hmodm : (0 - 1 : ℤ) % m = m - 1 := by
            simpa using neg_one_emod m hm
          rw [hmodm]
          have hrep : r + z ≡ (m - 1) * (2 * γ₂) + (r0 + z + 2 * γ₂ + 1) [ZMOD q] := by
            refine hrz_mod.trans ?_
            rw [Int.modEq_iff_dvd]
            refine ⟨1, ?_⟩
            rw [hr1_zero, hq]; ring
          exact highBits_of_rep_pos q γ₂ m hγ hm hq (r + z) (m - 1) (r0 + z + 2 * γ₂ + 1) hrep
            (by omega) (by omega) (by omega) (by omega)
        have hdiff : (0 : ℤ) ≠ (0 - 1) % m := by
          have hmodm : (0 - 1 : ℤ) % m = m - 1 := by
            simpa using neg_one_emod m hm
          rw [hmodm]; omega
        unfold useHint makeHint
        dsimp only
        rw [hm_eq, hprev]
        change (if decide (r1 ≠ (0 - 1) % m) then (if 0 < r0 then (r1 + 1) % m else (r1 - 1) % m) else r1) = (0 - 1) % m
        rw [hr1_zero]
        simp [hr0_pos]
    · have hr0_gt : -γ₂ < r0 := hne0 hr1_zero
      by_cases hstay : -γ₂ < r0 + z
      · apply h_same
        exact highBits_of_rep_pos q γ₂ m hγ hm hq (r + z) r1 (r0 + z) hrz_mod
          (by omega) hr1_hi hstay (by omega)
      · have hmodm : (r1 - 1) % m = r1 - 1 := Int.emod_eq_of_lt (by omega) (by omega)
        have hprev : highBits q γ₂ (r + z) = (r1 - 1) % m := by
          rw [hmodm]
          have hrep : r + z ≡ (r1 - 1) * (2 * γ₂) + (r0 + z + 2 * γ₂) [ZMOD q] := by
            have : r1 * (2 * γ₂) + (r0 + z) = (r1 - 1) * (2 * γ₂) + (r0 + z + 2 * γ₂) := by ring
            rwa [← this]
          by_cases hr1_one : r1 = 1
          · rw [hr1_one]
            apply highBits_of_rep_zero q γ₂ m hγ hm hq (r + z) (r0 + z + 2 * γ₂)
            · simpa [hr1_one] using hrep
            · omega
            · omega
          · exact highBits_of_rep_pos q γ₂ m hγ hm hq (r + z) (r1 - 1) (r0 + z + 2 * γ₂) hrep
              (by omega) (by omega) (by omega) (by omega)
        have hdiff : r1 ≠ (r1 - 1) % m := by rw [hmodm]; omega
        unfold useHint makeHint
        dsimp only
        rw [hm_eq, hprev]
        change (if decide (r1 ≠ (r1 - 1) % m) then (if 0 < r0 then (r1 + 1) % m else (r1 - 1) % m) else r1) = (r1 - 1) % m
        simp [hdiff, hr0_pos]

theorem useHint_boundary_failure (q γ₂ m : ℤ) (hγ : 1 ≤ γ₂) (hm3 : 3 ≤ m)
    (hq : q = 2 * m * γ₂ + 1) :
    useHint q γ₂ (makeHint q γ₂ (γ₂ + 1) 0) 0 = m - 1 ∧
    highBits q γ₂ (0 + (γ₂ + 1)) = 1 ∧
    useHint q γ₂ (makeHint q γ₂ (γ₂ + 1) 0) 0 ≠ highBits q γ₂ (0 + (γ₂ + 1)) := by
  have hm2 : 2 ≤ m := by omega
  have hd0 : decompose q γ₂ 0 = (0, 0) := by
    unfold decompose; dsimp only
    rw [Int.zero_emod]
    have hm0 : modPm 0 (2 * γ₂) = 0 := by
      have := modPm_eq_of_bounds 0 0 γ₂ hγ (by omega) (by omega)
      simpa using this
    rw [hm0, sub_self]
    have hne : (0 : ℤ) ≠ q - 1 := by nlinarith
    simp [hne]
  have hb0 : highBits q γ₂ 0 = 0 := by unfold highBits; rw [hd0]
  have hb1 : highBits q γ₂ (0 + (γ₂ + 1)) = 1 := by
    have hrep : 0 + (γ₂ + 1) ≡ 1 * (2 * γ₂) + (-(γ₂ - 1)) [ZMOD q] := by
      have : (0 + (γ₂ + 1) : ℤ) = 1 * (2 * γ₂) + (-(γ₂ - 1)) := by ring
      rw [this]
    exact highBits_of_rep_pos q γ₂ m hγ hm2 hq (0 + (γ₂ + 1)) 1 (-(γ₂ - 1)) hrep
      (by omega) (by omega) (by omega) (by omega)
  have hm_eq : (q - 1) / (2 * γ₂) = m := by
    have : q - 1 = m * (2 * γ₂) := by rw [hq]; ring
    rw [this, Int.mul_ediv_cancel m (by omega)]
  have huh : useHint q γ₂ (makeHint q γ₂ (γ₂ + 1) 0) 0 = m - 1 := by
    unfold useHint makeHint
    dsimp only
    rw [hb0, hb1, hd0, hm_eq]
    simp only [ne_eq, zero_ne_one, not_false_eq_true, decide_true, ↓reduceIte, lt_self_iff_false,
      zero_sub]
    exact neg_one_emod m hm2
  exact ⟨huh, hb1, by omega⟩

public theorem mldsa_decompose_makehint_usehint_lossless_and_sharp_proof :
    (∀ (q γ₂ m : ℤ), 1 ≤ γ₂ → 2 ≤ m → q = 2 * m * γ₂ + 1 →
      (∀ r : ℤ, let d := decompose q γ₂ r;
        r ≡ d.1 * (2 * γ₂) + d.2 [ZMOD q] ∧ 0 ≤ d.1 ∧ d.1 < m ∧ -γ₂ ≤ d.2 ∧ d.2 ≤ γ₂) ∧
      (∀ r z : ℤ, |z| ≤ γ₂ → useHint q γ₂ (makeHint q γ₂ z r) r = highBits q γ₂ (r + z)) ∧
      (3 ≤ m → useHint q γ₂ (makeHint q γ₂ (γ₂ + 1) 0) 0 = m - 1 ∧
        highBits q γ₂ (0 + (γ₂ + 1)) = 1 ∧
        useHint q γ₂ (makeHint q γ₂ (γ₂ + 1) 0) 0 ≠ highBits q γ₂ (0 + (γ₂ + 1)))) ∧
    (∀ r z : ℤ, |z| ≤ 95232 → useHint qDSA 95232 (makeHint qDSA 95232 z r) r = highBits qDSA 95232 (r + z)) ∧
    (useHint qDSA 95232 (makeHint qDSA 95232 95233 0) 0 = 43 ∧ highBits qDSA 95232 95233 = 1) ∧
    (∀ r z : ℤ, |z| ≤ 261888 → useHint qDSA 261888 (makeHint qDSA 261888 z r) r = highBits qDSA 261888 (r + z)) ∧
    (useHint qDSA 261888 (makeHint qDSA 261888 261889 0) 0 = 15 ∧ highBits qDSA 261888 261889 = 1) := by
  have hgen : ∀ (q γ₂ m : ℤ), 1 ≤ γ₂ → 2 ≤ m → q = 2 * m * γ₂ + 1 →
      (∀ r : ℤ, let d := decompose q γ₂ r;
        r ≡ d.1 * (2 * γ₂) + d.2 [ZMOD q] ∧ 0 ≤ d.1 ∧ d.1 < m ∧ -γ₂ ≤ d.2 ∧ d.2 ≤ γ₂) ∧
      (∀ r z : ℤ, |z| ≤ γ₂ → useHint q γ₂ (makeHint q γ₂ z r) r = highBits q γ₂ (r + z)) ∧
      (3 ≤ m → useHint q γ₂ (makeHint q γ₂ (γ₂ + 1) 0) 0 = m - 1 ∧
        highBits q γ₂ (0 + (γ₂ + 1)) = 1 ∧
        useHint q γ₂ (makeHint q γ₂ (γ₂ + 1) 0) 0 ≠ highBits q γ₂ (0 + (γ₂ + 1))) := by
    intro q γ₂ m hγ hm hq
    refine ⟨fun r => ?_, useHint_makeHint_lossless q γ₂ m hγ hm hq,
      fun hm3 => useHint_boundary_failure q γ₂ m hγ hm3 hq⟩
    obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := decompose_spec_detailed q γ₂ m hγ hm hq r
    exact ⟨h1, h2, h3, h4, h5⟩
  refine ⟨hgen, ?_, ⟨by decide, by decide⟩, ?_, ⟨by decide, by decide⟩⟩
  · exact (hgen qDSA 95232 44 (by norm_num) (by norm_num) (by decide)).2.1
  · exact (hgen qDSA 261888 16 (by norm_num) (by norm_num) (by decide)).2.1

end NistPQCBounds
