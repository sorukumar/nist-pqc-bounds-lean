/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import NistPQCBounds.Defs
public import NistPQCBounds.Thm2
public import NistPQCBounds.Thm4
import Mathlib.Tactic

namespace NistPQCBounds

theorem s16_bounds (x : ℤ) : -(2 ^ 15 : ℤ) ≤ s16 x ∧ s16 x ≤ 2 ^ 15 - 1 := by
  unfold s16; dsimp only
  have h1 : 0 ≤ x % (2 ^ 16 : ℤ) := Int.emod_nonneg x (by norm_num)
  have h2 : x % (2 ^ 16 : ℤ) < 2 ^ 16 := Int.emod_lt_of_pos x (by norm_num)
  split_ifs <;> omega

theorem s16_eq_self (x : ℤ) (h1 : -(2 ^ 15 : ℤ) ≤ x) (h2 : x ≤ 2 ^ 15 - 1) : s16 x = x := by
  unfold s16; dsimp only
  by_cases hx : 0 ≤ x
  · have hmod : x % (2 ^ 16 : ℤ) = x := Int.emod_eq_of_lt hx (by omega)
    rw [hmod]; split_ifs <;> omega
  · have hmod : x % (2 ^ 16 : ℤ) = x + 2 ^ 16 := by
      have := Int.add_emod_right x (2 ^ 16 : ℤ)
      rw [← this]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; split_ifs <;> omega

theorem s16_modEq (x : ℤ) : s16 x ≡ x [ZMOD (2 ^ 16 : ℤ)] := by
  unfold s16; dsimp only
  split_ifs
  · exact Int.mod_modEq x (2 ^ 16 : ℤ)
  · rw [Int.modEq_iff_dvd]
    rcases Int.modEq_iff_dvd.mp (Int.mod_modEq x (2 ^ 16 : ℤ)) with ⟨k, hk⟩
    exact ⟨k + 1, by linarith⟩

theorem montRedKEM_mul_R (a : ℤ) :
    montRedKEM a * (2 ^ 16 : ℤ) = a - s16 (a * qInvKEM) * qKEM := by
  unfold montRedKEM
  apply Int.ediv_mul_cancel
  have h1 : s16 (a * qInvKEM) ≡ a * qInvKEM [ZMOD (2 ^ 16 : ℤ)] := s16_modEq _
  have h2 : qInvKEM * qKEM ≡ 1 [ZMOD (2 ^ 16 : ℤ)] := by decide
  have h3 : s16 (a * qInvKEM) * qKEM ≡ a * (qInvKEM * qKEM) [ZMOD (2 ^ 16 : ℤ)] := by
    simpa [mul_assoc] using h1.mul_right qKEM
  have h4 : a * (qInvKEM * qKEM) ≡ a [ZMOD (2 ^ 16 : ℤ)] := by
    simpa [mul_one] using h2.mul_left a
  exact Int.modEq_iff_dvd.mp (h3.trans h4)

theorem montMulKEM_zero (ζ : ℤ) : montMulKEM ζ 0 = 0 := by
  unfold montMulKEM montRedKEM s16
  simp

theorem kemZetaMont_abs_le (k : ℕ) : |kemZetaMont k| ≤ 1664 := by
  unfold kemZetaMont; dsimp only
  have hlt : (powModStep 3329 1 zetaKEM (bitRev7 k) 7 * 2 ^ 16) % 3329 < 3329 :=
    Nat.mod_lt _ (by decide)
  have hq : qKEM = 3329 := rfl
  split_ifs <;> rw [abs_le] <;> omega

theorem montMulKEM_bound (ζ x : ℤ) (hζ : |ζ| ≤ 1664) (hx : |x| ≤ 2 ^ 15) :
    |montMulKEM ζ x| ≤ qKEM := by
  unfold montMulKEM
  have hmul := montRedKEM_mul_R (ζ * x)
  have ht := s16_bounds (ζ * x * qInvKEM)
  have ht_abs : |s16 (ζ * x * qInvKEM)| ≤ 2 ^ 15 := by rw [abs_le]; omega
  have hzx : |ζ * x| ≤ 1664 * 2 ^ 15 := by
    rw [abs_mul]
    exact mul_le_mul hζ hx (abs_nonneg _) (by norm_num)
  have hq : qKEM = 3329 := rfl
  have h1 : |montRedKEM (ζ * x) * (2 ^ 16 : ℤ)| = |montRedKEM (ζ * x)| * 2 ^ 16 := by
    rw [abs_mul]; norm_num
  have hnum : |montRedKEM (ζ * x)| * 2 ^ 16 ≤ 1664 * 2 ^ 15 + 2 ^ 15 * qKEM := by
    rw [← h1, hmul]
    calc |ζ * x - s16 (ζ * x * qInvKEM) * qKEM|
        ≤ |ζ * x| + |s16 (ζ * x * qInvKEM) * qKEM| := abs_sub _ _
      _ = |ζ * x| + |s16 (ζ * x * qInvKEM)| * qKEM := by
          rw [abs_mul (s16 _), abs_of_nonneg (a := qKEM) (by rw [hq]; norm_num)]
      _ ≤ 1664 * 2 ^ 15 + 2 ^ 15 * qKEM := by nlinarith
  rw [hq] at hnum ⊢
  omega

theorem invNTTPrefixKEM_zero (f : Fin 256 → ℤ) : invNTTPrefixKEM 0 f = f := rfl

theorem invNTTPrefixKEM_succ (k : ℕ) (f : Fin 256 → ℤ) :
    invNTTPrefixKEM (k + 1) f = invNTTLayerKEM k (invNTTPrefixKEM k f) := by
  unfold invNTTPrefixKEM
  rw [List.range_succ, List.foldl_append]
  rfl

theorem invNTTPrefixKEM_i16_zero (f : Fin 256 → ℤ) :
    invNTTPrefixKEM_i16 0 f = fun i => s16 (f i) := rfl

theorem invNTTPrefixKEM_i16_succ (k : ℕ) (f : Fin 256 → ℤ) :
    invNTTPrefixKEM_i16 (k + 1) f = invNTTLayerKEM_i16 k (invNTTPrefixKEM_i16 k f) := by
  unfold invNTTPrefixKEM_i16
  rw [List.range_succ, List.foldl_append]
  rfl

theorem invNTTPrefixKEM_safe_le3 (f : Fin 256 → ℤ) (hf : ∀ j, |f j| ≤ qKEM) :
    ∀ k ≤ 3,
      (∀ j, |invNTTPrefixKEM k f j| ≤ (2 ^ k : ℤ) * qKEM) ∧
      invNTTPrefixKEM_i16 k f = invNTTPrefixKEM k f := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨fun j => by simpa [invNTTPrefixKEM_zero] using hf j, ?_⟩
      funext i
      rw [invNTTPrefixKEM_i16_zero, invNTTPrefixKEM_zero]
      have hi := hf i
      have hq : qKEM = 3329 := rfl
      rw [abs_le] at hi
      exact s16_eq_self (f i) (by omega) (by omega)
  | succ k ih =>
      intro hk
      obtain ⟨hbnd, heq⟩ := ih (by omega)
      have h2kp1 : (2 ^ (k + 1) : ℤ) ≤ 8 :=
        calc (2 : ℤ) ^ (k + 1) ≤ (2 : ℤ) ^ 3 := pow_le_pow_right₀ (by norm_num) hk
          _ = 8 := by norm_num
      have hq : qKEM = 3329 := rfl
      have hpair : ∀ a b : Fin 256,
          |invNTTPrefixKEM k f a| + |invNTTPrefixKEM k f b| ≤ (2 ^ (k + 1) : ℤ) * qKEM := by
        intro a b
        have ha := hbnd a; have hb := hbnd b
        have hpow : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by ring
        nlinarith
      refine ⟨?_, ?_⟩
      · intro i
        rw [invNTTPrefixKEM_succ]
        unfold invNTTLayerKEM; dsimp only
        split_ifs
        · exact le_trans (abs_add_le _ _) (hpair i _)
        · set j : Fin 256 := ⟨(i.val - 2 ^ (k + 1)) % 256, Nat.mod_lt _ (by decide)⟩
          have hdiff : |invNTTPrefixKEM k f i - invNTTPrefixKEM k f j| ≤ 2 ^ 15 := by
            calc |invNTTPrefixKEM k f i - invNTTPrefixKEM k f j|
                ≤ |invNTTPrefixKEM k f i| + |invNTTPrefixKEM k f j| := abs_sub _ _
              _ ≤ (2 ^ (k + 1) : ℤ) * qKEM := hpair i j
              _ ≤ 2 ^ 15 := by nlinarith
          have hm := montMulKEM_bound (kemZetaMont (2 ^ (7 - k) - 1 - i.val / (2 * 2 ^ (k + 1))))
            (invNTTPrefixKEM k f i - invNTTPrefixKEM k f j) (kemZetaMont_abs_le _) hdiff
          have h1 : (1 : ℤ) ≤ (2 ^ (k + 1) : ℤ) := one_le_pow₀ (by norm_num)
          nlinarith
      · rw [invNTTPrefixKEM_i16_succ, invNTTPrefixKEM_succ, heq]
        funext i
        unfold invNTTLayerKEM_i16 invNTTLayerKEM; dsimp only
        split_ifs
        · set j : Fin 256 := ⟨(i.val + 2 ^ (k + 1)) % 256, Nat.mod_lt _ (by decide)⟩
          have habs : |invNTTPrefixKEM k f i + invNTTPrefixKEM k f j| ≤ 2 ^ 15 - 1 := by
            calc |invNTTPrefixKEM k f i + invNTTPrefixKEM k f j|
                ≤ |invNTTPrefixKEM k f i| + |invNTTPrefixKEM k f j| := abs_add_le _ _
              _ ≤ (2 ^ (k + 1) : ℤ) * qKEM := hpair i j
              _ ≤ 2 ^ 15 - 1 := by nlinarith
          rw [abs_le] at habs
          exact s16_eq_self _ (by omega) (by omega)
        · set j : Fin 256 := ⟨(i.val - 2 ^ (k + 1)) % 256, Nat.mod_lt _ (by decide)⟩
          have habs : |invNTTPrefixKEM k f i - invNTTPrefixKEM k f j| ≤ 2 ^ 15 - 1 := by
            calc |invNTTPrefixKEM k f i - invNTTPrefixKEM k f j|
                ≤ |invNTTPrefixKEM k f i| + |invNTTPrefixKEM k f j| := abs_sub _ _
              _ ≤ (2 ^ (k + 1) : ℤ) * qKEM := hpair i j
              _ ≤ 2 ^ 15 - 1 := by nlinarith
          rw [abs_le] at habs
          rw [s16_eq_self _ (by omega) (by omega)]

theorem invNTTPrefixKEM_const (c : ℤ) :
    ∀ k ≤ 7, ∀ i : Fin 256,
      invNTTPrefixKEM k (fun _ => c) i = if 2 ^ k ∣ (i.val / 2) then (2 ^ k : ℤ) * c else 0 := by
  intro k
  induction k with
  | zero =>
      intro _ i
      rw [invNTTPrefixKEM_zero]; simp
  | succ k ih =>
      intro hk i
      have hk7 : k + 1 < 8 := by omega
      have ih' := ih (by omega)
      rw [invNTTPrefixKEM_succ]
      unfold invNTTLayerKEM; dsimp only
      have hdiv_eq : i.val / 2 ^ (k + 1) = (i.val / 2) / 2 ^ k := by
        rw [Nat.div_div_eq_div_mul, mul_comm, ← pow_succ]
      by_cases hev : (i.val / 2 ^ (k + 1)) % 2 = 0
      · simp only [hev, ↓reduceIte]
        set j : Fin 256 := ⟨(i.val + 2 ^ (k + 1)) % 256, Nat.mod_lt _ (by decide)⟩
        have hjval : j.val = i.val + 2 ^ (k + 1) :=
          Nat.mod_eq_of_lt (invNTT_partner_lt hk7 i.isLt hev)
        have hjdiv : j.val / 2 = i.val / 2 + 2 ^ k := by
          rw [hjval]
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          rw [hpow, Nat.add_mul_div_left _ _ (by norm_num)]
        have hiff : 2 ^ k ∣ (i.val / 2) ↔ 2 ^ k ∣ (j.val / 2) := by
          rw [hjdiv, pow2_dvd_add_iff]
        have hdvd : 2 ^ (k + 1) ∣ (i.val / 2) ↔ 2 ^ k ∣ (i.val / 2) := by
          rw [pow2_succ_dvd_iff, ← hdiv_eq]; simp [hev]
        rw [ih' i, ih' j]
        by_cases hd : 2 ^ k ∣ (i.val / 2)
        · have hdj := hiff.mp hd
          have hd' := hdvd.mpr hd
          simp only [hd, hdj, hd', ↓reduceIte]; ring
        · have hdj : ¬ 2 ^ k ∣ (j.val / 2) := fun h => hd (hiff.mpr h)
          have hd' : ¬ 2 ^ (k + 1) ∣ (i.val / 2) := fun h => hd (hdvd.mp h)
          simp only [hd, hdj, hd', ↓reduceIte, add_zero]
      · simp only [hev, ↓reduceIte]
        have hd' : ¬ 2 ^ (k + 1) ∣ (i.val / 2) := by
          rw [pow2_succ_dvd_iff, ← hdiv_eq]; intro h; exact hev h.2
        set j : Fin 256 := ⟨(i.val - 2 ^ (k + 1)) % 256, Nat.mod_lt _ (by decide)⟩
        have hi := i.isLt
        have hge : 2 ^ (k + 1) ≤ i.val := invNTT_partner_ge hev
        have hjval : j.val = i.val - 2 ^ (k + 1) := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
        have hjdiv : j.val / 2 = i.val / 2 - 2 ^ k := by
          rw [hjval]
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        have hge2 : 2 ^ k ≤ i.val / 2 := by
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        have hiff : 2 ^ k ∣ (i.val / 2) ↔ 2 ^ k ∣ (j.val / 2) := by
          rw [hjdiv, pow2_dvd_sub_iff hge2]
        rw [ih' i, ih' j]
        simp only [hd', ↓reduceIte]
        by_cases hd : 2 ^ k ∣ (i.val / 2)
        · have hdj := hiff.mp hd
          simp only [hd, hdj, ↓reduceIte, sub_self, montMulKEM_zero]
        · have hdj : ¬ 2 ^ k ∣ (j.val / 2) := fun h => hd (hiff.mpr h)
          simp only [hd, hdj, ↓reduceIte, sub_self, montMulKEM_zero]

public theorem mlkem_invntt_int16_layer4_overflow_proof :
    (∀ f : Fin 256 → ℤ, (∀ j, |f j| ≤ qKEM) →
      (∀ k ≤ 3, ∀ j, -(2 ^ 15) ≤ invNTTPrefixKEM k f j ∧ invNTTPrefixKEM k f j ≤ 2 ^ 15 - 1 ∧
        invNTTPrefixKEM_i16 k f j = invNTTPrefixKEM k f j) ∧
      (∀ j, |invNTTPrefixKEM 3 f j| ≤ 8 * qKEM)) ∧
    invNTTPrefixKEM 3 (fun _ => qKEM) 0 = 26632 ∧ (26632 : ℤ) ≤ 32767 ∧
    invNTTPrefixKEM 4 (fun _ => qKEM) 0 = 53264 ∧ (32767 : ℤ) < 53264 ∧
    invNTTPrefixKEM_i16 4 (fun _ => qKEM) 0 = -12272 ∧
    (invNTTPrefixKEM 4 (fun _ => qKEM) 0 - invNTTPrefixKEM_i16 4 (fun _ => qKEM) 0) % qKEM = 2285 := by
  have h3 : invNTTPrefixKEM 3 (fun _ => qKEM) 0 = 26632 := by
    rw [invNTTPrefixKEM_const qKEM 3 (by omega) 0]; decide
  have h4 : invNTTPrefixKEM 4 (fun _ => qKEM) 0 = 53264 := by
    rw [invNTTPrefixKEM_const qKEM 4 (by omega) 0]; decide
  have h4i : invNTTPrefixKEM_i16 4 (fun _ => qKEM) 0 = -12272 := by
    rw [invNTTPrefixKEM_i16_succ 3]
    have hsafe := (invNTTPrefixKEM_safe_le3 (fun _ => qKEM) (fun _ => by decide) 3 (le_refl 3)).2
    rw [hsafe]
    unfold invNTTLayerKEM_i16; dsimp only
    simp only [Fin.val_zero, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
    rw [invNTTPrefixKEM_const qKEM 3 (by omega) 0,
        invNTTPrefixKEM_const qKEM 3 (by omega) ⟨(0 + 2 ^ 4) % 256, Nat.mod_lt _ (by decide)⟩]
    decide
  refine ⟨?_, h3, by decide, h4, by decide, h4i, ?_⟩
  · intro f hf
    have hs := invNTTPrefixKEM_safe_le3 f hf
    refine ⟨?_, ?_⟩
    · intro k hk j
      have hbj := (hs k hk).1 j
      have heq := congrFun (hs k hk).2 j
      have h2k : (2 ^ k : ℤ) ≤ 8 :=
        calc (2 : ℤ) ^ k ≤ (2 : ℤ) ^ 3 := pow_le_pow_right₀ (by norm_num) hk
          _ = 8 := by norm_num
      have hq : qKEM = 3329 := rfl
      rw [abs_le] at hbj
      exact ⟨by nlinarith, by nlinarith, heq⟩
    · intro j
      have h := (hs 3 (le_refl 3)).1 j
      norm_num at h
      exact h
  · rw [h4, h4i]; decide

end NistPQCBounds
