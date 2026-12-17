/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import NistPQCBounds.Defs
public import NistPQCBounds.Thm1
public import NistPQCBounds.Thm2
import Mathlib.Tactic

namespace NistPQCBounds

theorem invNTTPrefixDSA_zero (f : Fin 256 → ℤ) : invNTTPrefixDSA 0 f = f := rfl

theorem invNTTPrefixDSA_succ (k : ℕ) (f : Fin 256 → ℤ) :
    invNTTPrefixDSA (k + 1) f = invNTTLayerDSA k (invNTTPrefixDSA k f) := by
  unfold invNTTPrefixDSA
  rw [List.range_succ, List.foldl_append]
  rfl

theorem invNTTPrefixDSA_i32_zero (f : Fin 256 → ℤ) :
    invNTTPrefixDSA_i32 0 f = fun i => s32 (f i) := rfl

theorem invNTTPrefixDSA_i32_succ (k : ℕ) (f : Fin 256 → ℤ) :
    invNTTPrefixDSA_i32 (k + 1) f = invNTTLayerDSA_i32 k (invNTTPrefixDSA_i32 k f) := by
  unfold invNTTPrefixDSA_i32
  rw [List.range_succ, List.foldl_append]
  rfl

theorem montMulDSA_zero (ζ : ℤ) : montMulDSA ζ 0 = 0 := by
  unfold montMulDSA montRedDSA s32
  simp

public theorem pow2_dvd_add_iff {k a : ℕ} : 2 ^ k ∣ (a + 2 ^ k) ↔ 2 ^ k ∣ a := by
  constructor
  · rintro ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      by_contra h
      have h0 : m = 0 := by omega
      subst h0
      have : 0 < 2 ^ k := by positivity
      omega
    exact ⟨m - 1, by
      have : 2 ^ k * (m - 1) + 2 ^ k = 2 ^ k * m := by
        cases m with
        | zero => omega
        | succ m' => simp [Nat.mul_succ]
      omega⟩
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by rw [hm, Nat.mul_succ]⟩

public theorem pow2_dvd_sub_iff {k a : ℕ} (hle : 2 ^ k ≤ a) : 2 ^ k ∣ (a - 2 ^ k) ↔ 2 ^ k ∣ a := by
  have h : a - 2 ^ k + 2 ^ k = a := Nat.sub_add_cancel hle
  rw [← pow2_dvd_add_iff (k := k) (a := a - 2 ^ k), h]

public theorem pow2_succ_dvd_iff {k a : ℕ} :
    2 ^ (k + 1) ∣ a ↔ 2 ^ k ∣ a ∧ (a / 2 ^ k) % 2 = 0 := by
  have hpos : 0 < 2 ^ k := by positivity
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨⟨2 * m, by ring⟩, ?_⟩
    have h1 : 2 ^ (k + 1) * m = 2 ^ k * (2 * m) := by ring
    rw [h1, Nat.mul_div_right _ hpos]
    omega
  · rintro ⟨⟨m, rfl⟩, hev⟩
    rw [Nat.mul_div_right _ hpos] at hev
    have hm2 : m = 2 * (m / 2) := by omega
    refine ⟨m / 2, ?_⟩
    calc 2 ^ k * m = 2 ^ k * (2 * (m / 2)) := by rw [← hm2]
      _ = 2 ^ (k + 1) * (m / 2) := by ring

public theorem invNTT_partner_lt {k i : ℕ} (hk : k < 8) (hi : i < 256) (heven : (i / 2 ^ k) % 2 = 0) :
    i + 2 ^ k < 256 := by
  have hpos : 0 < 2 ^ k := by positivity
  have hmul : 2 ^ (8 - k) * 2 ^ k = 256 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]; norm_num
  have hq : i / 2 ^ k < 2 ^ (8 - k) := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    omega
  have h2 : 2 ∣ 2 ^ (8 - k) := by
    have : 8 - k = (7 - k) + 1 := by omega
    rw [this, pow_succ]
    exact dvd_mul_left 2 _
  have hq1 : i / 2 ^ k + 1 < 2 ^ (8 - k) := by omega
  have hdiv := Nat.div_add_mod i (2 ^ k)
  have hmod := Nat.mod_lt i hpos
  have hle : (i / 2 ^ k + 2) * 2 ^ k ≤ 2 ^ (8 - k) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
  nlinarith

public theorem invNTT_partner_ge {k i : ℕ} (hodd : (i / 2 ^ k) % 2 ≠ 0) : 2 ^ k ≤ i := by
  by_contra h
  have : i / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
  omega

theorem invNTT_twiddle_lt {k i : ℕ} (hk : k < 8) :
    2 ^ (8 - k) - 1 - i / (2 * 2 ^ k) < 256 := by
  have h1 : 2 ^ (8 - k) ≤ 256 :=
    calc 2 ^ (8 - k) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 256 := by norm_num
  have hpos : 0 < 2 ^ (8 - k) := by positivity
  exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega)

theorem invNTT_safe_invariant (f : Fin 256 → ℤ) (hf : ∀ j, |f j| ≤ 8388607) :
    ∀ k ≤ 8,
      invNTTPrefixDSA_i32 k f = invNTTPrefixDSA k f ∧
      ∀ i : Fin 256,
        if 2 ^ k ∣ i.val then |invNTTPrefixDSA k f i| ≤ (2 ^ k : ℤ) * 8388607
        else |invNTTPrefixDSA k f i| ≤ (2 ^ (k - 1) : ℤ) * 6285312 := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · funext i
        rw [invNTTPrefixDSA_i32_zero, invNTTPrefixDSA_zero]
        have hi := hf i
        rw [abs_le] at hi
        exact s32_eq_self (f i) (by omega) (by omega)
      · intro i
        rw [invNTTPrefixDSA_zero]
        simp only [pow_zero, one_dvd, ↓reduceIte, one_mul]
        exact hf i
  | succ k ih =>
      intro hk
      have hk8 : k < 8 := by omega
      obtain ⟨heq, hbnd⟩ := ih (by omega)
      have h2k_le : (2 ^ (k + 1) : ℤ) ≤ 256 :=
        calc (2 : ℤ) ^ (k + 1) ≤ (2 : ℤ) ^ 8 := pow_le_pow_right₀ (by norm_num) hk
          _ = 256 := by norm_num
      have h2km1_le : (2 ^ k : ℤ) ≤ 128 :=
        calc (2 : ℤ) ^ k ≤ (2 : ℤ) ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 128 := by norm_num
      have hsum_safe : ∀ i j : Fin 256, (2 ^ k ∣ i.val ↔ 2 ^ k ∣ j.val) →
          |invNTTPrefixDSA k f i| + |invNTTPrefixDSA k f j| ≤
            if 2 ^ k ∣ i.val then (2 ^ (k + 1) : ℤ) * 8388607
            else (2 ^ k : ℤ) * 6285312 := by
        intro i j hiff
        have hbi := hbnd i
        have hbj := hbnd j
        by_cases hd : 2 ^ k ∣ i.val
        · have hdj : 2 ^ k ∣ j.val := hiff.mp hd
          simp only [hd, hdj, ↓reduceIte] at hbi hbj ⊢
          have hpow : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by ring
          linarith
        · have hdj : ¬ 2 ^ k ∣ j.val := fun h => hd (hiff.mpr h)
          simp only [hd, hdj, ↓reduceIte] at hbi hbj ⊢
          have hk1 : 1 ≤ k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            subst hk0
            exact hd (one_dvd _)
          have hpow : (2 ^ k : ℤ) = 2 * (2 ^ (k - 1) : ℤ) := by
            cases k with
            | zero => omega
            | succ k' => simp [pow_succ]; ring
          linarith
      refine ⟨?_, ?_⟩
      · rw [invNTTPrefixDSA_i32_succ, invNTTPrefixDSA_succ, heq]
        funext i
        unfold invNTTLayerDSA_i32 invNTTLayerDSA
        dsimp only
        by_cases hev : (i.val / 2 ^ k) % 2 = 0
        · simp only [hev, ↓reduceIte]
          set j : Fin 256 := ⟨(i.val + 2 ^ k) % 256, Nat.mod_lt _ (by decide)⟩
          have hjval : j.val = i.val + 2 ^ k :=
            Nat.mod_eq_of_lt (invNTT_partner_lt hk8 i.isLt hev)
          have hiff : 2 ^ k ∣ i.val ↔ 2 ^ k ∣ j.val := by rw [hjval, pow2_dvd_add_iff]
          have hs := hsum_safe i j hiff
          have habs : |invNTTPrefixDSA k f i + invNTTPrefixDSA k f j| ≤ 2 ^ 31 - 1 := by
            calc |invNTTPrefixDSA k f i + invNTTPrefixDSA k f j|
                ≤ |invNTTPrefixDSA k f i| + |invNTTPrefixDSA k f j| := abs_add_le _ _
              _ ≤ 2 ^ 31 - 1 := by
                  split_ifs at hs <;> nlinarith
          rw [abs_le] at habs
          exact s32_eq_self _ (by omega) (by omega)
        · simp only [hev, ↓reduceIte]
          set j : Fin 256 := ⟨(i.val - 2 ^ k) % 256, Nat.mod_lt _ (by decide)⟩
          have hi := i.isLt
          have hge : 2 ^ k ≤ i.val := invNTT_partner_ge hev
          have hjval : j.val = i.val - 2 ^ k := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
          have hiff : 2 ^ k ∣ i.val ↔ 2 ^ k ∣ j.val := by rw [hjval, pow2_dvd_sub_iff hge]
          have hs := hsum_safe i j hiff
          have habs : |invNTTPrefixDSA k f j - invNTTPrefixDSA k f i| ≤ 2 ^ 31 - 1 := by
            calc |invNTTPrefixDSA k f j - invNTTPrefixDSA k f i|
                ≤ |invNTTPrefixDSA k f j| + |invNTTPrefixDSA k f i| := abs_sub _ _
              _ = |invNTTPrefixDSA k f i| + |invNTTPrefixDSA k f j| := add_comm _ _
              _ ≤ 2 ^ 31 - 1 := by
                  split_ifs at hs <;> nlinarith
          rw [abs_le] at habs
          rw [s32_eq_self _ (by omega) (by omega)]
      · intro i
        rw [invNTTPrefixDSA_succ]
        unfold invNTTLayerDSA
        dsimp only
        by_cases hev : (i.val / 2 ^ k) % 2 = 0
        · simp only [hev, ↓reduceIte]
          set j : Fin 256 := ⟨(i.val + 2 ^ k) % 256, Nat.mod_lt _ (by decide)⟩
          have hjval : j.val = i.val + 2 ^ k :=
            Nat.mod_eq_of_lt (invNTT_partner_lt hk8 i.isLt hev)
          have hiff : 2 ^ k ∣ i.val ↔ 2 ^ k ∣ j.val := by rw [hjval, pow2_dvd_add_iff]
          have hs := hsum_safe i j hiff
          have hdvd : 2 ^ (k + 1) ∣ i.val ↔ 2 ^ k ∣ i.val := by
            rw [pow2_succ_dvd_iff]; simp [hev]
          by_cases hd : 2 ^ k ∣ i.val
          · have hd' : 2 ^ (k + 1) ∣ i.val := hdvd.mpr hd
            simp only [hd', ↓reduceIte]
            simp only [hd, ↓reduceIte] at hs
            exact le_trans (abs_add_le _ _) hs
          · have hd' : ¬ 2 ^ (k + 1) ∣ i.val := fun h => hd (hdvd.mp h)
            simp only [hd', ↓reduceIte, Nat.add_sub_cancel]
            simp only [hd, ↓reduceIte] at hs
            exact le_trans (abs_add_le _ _) hs
        · simp only [hev, ↓reduceIte]
          have hd' : ¬ 2 ^ (k + 1) ∣ i.val := by
            rw [pow2_succ_dvd_iff]; intro h; exact hev h.2
          simp only [hd', ↓reduceIte, Nat.add_sub_cancel]
          set j : Fin 256 := ⟨(i.val - 2 ^ k) % 256, Nat.mod_lt _ (by decide)⟩
          have hi := i.isLt
          have hge : 2 ^ k ≤ i.val := invNTT_partner_ge hev
          have hjval : j.val = i.val - 2 ^ k := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
          have hiff : 2 ^ k ∣ i.val ↔ 2 ^ k ∣ j.val := by rw [hjval, pow2_dvd_sub_iff hge]
          have hs := hsum_safe i j hiff
          have habs : |invNTTPrefixDSA k f j - invNTTPrefixDSA k f i| ≤ 2 ^ 31 - 1 := by
            calc |invNTTPrefixDSA k f j - invNTTPrefixDSA k f i|
                ≤ |invNTTPrefixDSA k f j| + |invNTTPrefixDSA k f i| := abs_sub _ _
              _ = |invNTTPrefixDSA k f i| + |invNTTPrefixDSA k f j| := add_comm _ _
              _ ≤ 2 ^ 31 - 1 := by
                  split_ifs at hs <;> nlinarith
          have hζ : |-dsaZetaMont (2 ^ (8 - k) - 1 - i.val / (2 * 2 ^ k))| ≤ 4190208 := by
            rw [abs_neg]
            exact le_trans (dsaZetaMont_bound_all _ (invNTT_twiddle_lt hk8)) (by norm_num)
          have hmul : |montMulDSA (-dsaZetaMont (2 ^ (8 - k) - 1 - i.val / (2 * 2 ^ k)))
              (invNTTPrefixDSA k f j - invNTTPrefixDSA k f i)| ≤ 6285312 := by
            have h34 := montmul_twiddle_three_quarter_bound_proof.2.2.2.1
            rw [abs_le] at habs
            exact h34 _ _ hζ (by omega) (by omega)
          have h1le : (1 : ℤ) ≤ (2 ^ k : ℤ) := one_le_pow₀ (by norm_num)
          nlinarith

theorem invNTTPrefixDSA_const (c : ℤ) :
    ∀ k ≤ 8, ∀ i : Fin 256,
      invNTTPrefixDSA k (fun _ => c) i = if 2 ^ k ∣ i.val then (2 ^ k : ℤ) * c else 0 := by
  intro k
  induction k with
  | zero =>
      intro _ i
      rw [invNTTPrefixDSA_zero]
      simp
  | succ k ih =>
      intro hk i
      have hk8 : k < 8 := by omega
      have ih' := ih (by omega)
      rw [invNTTPrefixDSA_succ]
      unfold invNTTLayerDSA
      dsimp only
      by_cases hev : (i.val / 2 ^ k) % 2 = 0
      · simp only [hev, ↓reduceIte]
        set j : Fin 256 := ⟨(i.val + 2 ^ k) % 256, Nat.mod_lt _ (by decide)⟩
        have hjval : j.val = i.val + 2 ^ k :=
          Nat.mod_eq_of_lt (invNTT_partner_lt hk8 i.isLt hev)
        have hiff : 2 ^ k ∣ i.val ↔ 2 ^ k ∣ j.val := by rw [hjval, pow2_dvd_add_iff]
        have hdvd : 2 ^ (k + 1) ∣ i.val ↔ 2 ^ k ∣ i.val := by
          rw [pow2_succ_dvd_iff]; simp [hev]
        rw [ih' i, ih' j]
        by_cases hd : 2 ^ k ∣ i.val
        · have hdj : 2 ^ k ∣ j.val := hiff.mp hd
          have hd' : 2 ^ (k + 1) ∣ i.val := hdvd.mpr hd
          simp only [hd, hdj, hd', ↓reduceIte]
          ring
        · have hdj : ¬ 2 ^ k ∣ j.val := fun h => hd (hiff.mpr h)
          have hd' : ¬ 2 ^ (k + 1) ∣ i.val := fun h => hd (hdvd.mp h)
          simp only [hd, hdj, hd', ↓reduceIte, add_zero]
      · simp only [hev, ↓reduceIte]
        have hd' : ¬ 2 ^ (k + 1) ∣ i.val := by
          rw [pow2_succ_dvd_iff]; intro h; exact hev h.2
        set j : Fin 256 := ⟨(i.val - 2 ^ k) % 256, Nat.mod_lt _ (by decide)⟩
        have hi := i.isLt
        have hge : 2 ^ k ≤ i.val := invNTT_partner_ge hev
        have hjval : j.val = i.val - 2 ^ k := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
        have hiff : 2 ^ k ∣ i.val ↔ 2 ^ k ∣ j.val := by rw [hjval, pow2_dvd_sub_iff hge]
        rw [ih' j, ih' i]
        simp only [hd', ↓reduceIte]
        by_cases hd : 2 ^ k ∣ i.val
        · have hdj : 2 ^ k ∣ j.val := hiff.mp hd
          simp only [hd, hdj, ↓reduceIte, sub_self, montMulDSA_zero]
        · have hdj : ¬ 2 ^ k ∣ j.val := fun h => hd (hiff.mpr h)
          simp only [hd, hdj, ↓reduceIte, sub_self, montMulDSA_zero]

theorem invNTTPrefixDSA_i32_const_8388608 :
    ∀ k ≤ 7, invNTTPrefixDSA_i32 k (fun _ => 8388608) = invNTTPrefixDSA k (fun _ => 8388608) := by
  intro k
  induction k with
  | zero =>
      intro _
      funext i
      rw [invNTTPrefixDSA_i32_zero, invNTTPrefixDSA_zero]
      exact s32_eq_self 8388608 (by norm_num) (by norm_num)
  | succ k ih =>
      intro hk
      rw [invNTTPrefixDSA_i32_succ, invNTTPrefixDSA_succ, ih (by omega)]
      funext i
      unfold invNTTLayerDSA_i32 invNTTLayerDSA
      dsimp only
      have h2k_pos : (0 : ℤ) ≤ (2 ^ k : ℤ) := by positivity
      have h2k : (2 ^ (k + 1) : ℤ) ≤ 128 :=
        calc (2 : ℤ) ^ (k + 1) ≤ (2 : ℤ) ^ 7 := pow_le_pow_right₀ (by norm_num) hk
          _ = 128 := by norm_num
      by_cases hev : (i.val / 2 ^ k) % 2 = 0
      · simp only [hev, ↓reduceIte]
        set j : Fin 256 := ⟨(i.val + 2 ^ k) % 256, Nat.mod_lt _ (by decide)⟩
        rw [invNTTPrefixDSA_const 8388608 k (by omega) i,
            invNTTPrefixDSA_const 8388608 k (by omega) j]
        have hpow : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by ring
        split_ifs <;> exact s32_eq_self _ (by nlinarith) (by nlinarith)
      · simp only [hev, ↓reduceIte]
        set j : Fin 256 := ⟨(i.val - 2 ^ k) % 256, Nat.mod_lt _ (by decide)⟩
        rw [invNTTPrefixDSA_const 8388608 k (by omega) j,
            invNTTPrefixDSA_const 8388608 k (by omega) i]
        have hi := i.isLt
        have hge : 2 ^ k ≤ i.val := invNTT_partner_ge hev
        have hjval : j.val = i.val - 2 ^ k := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
        have hiff : 2 ^ k ∣ i.val ↔ 2 ^ k ∣ j.val := by rw [hjval, pow2_dvd_sub_iff hge]
        by_cases hd : 2 ^ k ∣ i.val
        · have hdj : 2 ^ k ∣ j.val := hiff.mp hd
          simp only [hd, hdj, ↓reduceIte, sub_self]
          rw [s32_eq_self 0 (by norm_num) (by norm_num)]
        · have hdj : ¬ 2 ^ k ∣ j.val := fun h => hd (hiff.mpr h)
          simp only [hd, hdj, ↓reduceIte, sub_self]
          rw [s32_eq_self 0 (by norm_num) (by norm_num)]

public theorem mldsa_invntt_critical_threshold_and_overflow_witness_proof :
    (∀ f : Fin 256 → ℤ, (∀ j, |f j| ≤ 8388607) →
      (∀ k ≤ 8, ∀ j, -(2 ^ 31) ≤ invNTTPrefixDSA k f j ∧ invNTTPrefixDSA k f j ≤ 2 ^ 31 - 1) ∧
      invNTTDSA_i32 f = invNTTDSA f ∧ |invNTTDSA f 0| ≤ 2147483392 ∧
      (∀ j : Fin 256, j ≠ 0 → |invNTTDSA f j| ≤ 804519936)) ∧
    (invNTTDSA (fun _ => 8388608) 0 = 2147483648 ∧
      invNTTDSA_i32 (fun _ => 8388608) 0 = -(2 ^ 31) ∧
      (invNTTDSA (fun _ => 8388608) 0 - invNTTDSA_i32 (fun _ => 8388608) 0) % qDSA = 4193792) ∧
    (invNTTPrefixDSA 6 (fun _ => 4 * qDSA) 0 ≤ 2 ^ 31 - 1 ∧ 2 ^ 31 - 1 < invNTTPrefixDSA 7 (fun _ => 4 * qDSA) 0) ∧
    (invNTTPrefixDSA 5 (fun _ => 5 * qDSA) 0 ≤ 2 ^ 31 - 1 ∧ 2 ^ 31 - 1 < invNTTPrefixDSA 6 (fun _ => 5 * qDSA) 0) ∧
    (invNTTPrefixDSA 5 (fun _ => 7 * qDSA) 0 ≤ 2 ^ 31 - 1 ∧ 2 ^ 31 - 1 < invNTTPrefixDSA 6 (fun _ => 7 * qDSA) 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hinv := invNTT_safe_invariant f hf
    refine ⟨?_, (hinv 8 (le_refl 8)).1, ?_, ?_⟩
    · intro k hk j
      have hbj := (hinv k hk).2 j
      have h2k : (2 ^ k : ℤ) ≤ 256 :=
        calc (2 : ℤ) ^ k ≤ (2 : ℤ) ^ 8 := pow_le_pow_right₀ (by norm_num) hk
          _ = 256 := by norm_num
      have h2km1 : (2 ^ (k - 1) : ℤ) ≤ 128 :=
        calc (2 : ℤ) ^ (k - 1) ≤ (2 : ℤ) ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 128 := by norm_num
      split_ifs at hbj
      · rw [abs_le] at hbj; constructor <;> nlinarith
      · rw [abs_le] at hbj; constructor <;> nlinarith
    · have h0 := (hinv 8 (le_refl 8)).2 0
      unfold invNTTDSA
      simp only [Fin.val_zero, dvd_zero, ↓reduceIte] at h0
      norm_num at h0
      exact h0
    · intro j hj
      have hbj := (hinv 8 (le_refl 8)).2 j
      have hndvd : ¬ (2 ^ 8 ∣ j.val) := by
        intro h
        rcases h with ⟨m, hm⟩
        have hjlt := j.isLt
        have hm0 : m = 0 := by omega
        subst hm0
        apply hj
        exact Fin.ext (by omega)
      unfold invNTTDSA
      simp only [hndvd, ↓reduceIte] at hbj
      norm_num at hbj
      exact hbj
  · have hex : invNTTDSA (fun _ => 8388608) 0 = 2147483648 := by
      unfold invNTTDSA
      rw [invNTTPrefixDSA_const 8388608 8 (le_refl 8) 0]
      norm_num
    have hi32 : invNTTDSA_i32 (fun _ => 8388608) 0 = -(2 ^ 31) := by
      unfold invNTTDSA_i32
      rw [invNTTPrefixDSA_i32_succ 7, invNTTPrefixDSA_i32_const_8388608 7 (le_refl 7)]
      unfold invNTTLayerDSA_i32
      dsimp only
      simp only [Fin.val_zero, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
      rw [invNTTPrefixDSA_const 8388608 7 (by omega) 0,
          invNTTPrefixDSA_const 8388608 7 (by omega) ⟨(0 + 2 ^ 7) % 256, Nat.mod_lt _ (by decide)⟩]
      decide
    refine ⟨hex, hi32, ?_⟩
    rw [hex, hi32]
    decide
  · rw [invNTTPrefixDSA_const (4 * qDSA) 6 (by omega) 0,
        invNTTPrefixDSA_const (4 * qDSA) 7 (by omega) 0]
    decide
  · rw [invNTTPrefixDSA_const (5 * qDSA) 5 (by omega) 0,
        invNTTPrefixDSA_const (5 * qDSA) 6 (by omega) 0]
    decide
  · rw [invNTTPrefixDSA_const (7 * qDSA) 5 (by omega) 0,
        invNTTPrefixDSA_const (7 * qDSA) 6 (by omega) 0]
    decide

end NistPQCBounds
