/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import NistPQCBounds.Defs
public import NistPQCBounds.Thm2
import Mathlib.Tactic

namespace NistPQCBounds

open scoped BigOperators
open Finset

theorem exact_integer_recovery (q β y z : ℤ) (hq : 0 < q) (hmod : z ≡ y [ZMOD q])
    (hy : |y| ≤ β) (hz : |z| < q - β) : z = y ∧ |z| ≤ β := by
  have hdvd : q ∣ (z - y) := Int.modEq_iff_dvd.mp hmod.symm
  have habs : |z - y| < q := by
    calc |z - y| ≤ |z| + |y| := abs_sub z y
      _ < (q - β) + β := by linarith
      _ = q := by ring
  rcases hdvd with ⟨k, hk⟩
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : 1 ≤ |k| := Int.one_le_abs hne
    have h2 : q ≤ |z - y| := by
      rw [hk, abs_mul, abs_of_pos hq]
      nlinarith
    omega
  subst hk0
  have hzy : z = y := by omega
  exact ⟨hzy, hzy ▸ hy⟩

theorem negacyclicMul256_sparse_bound (c s : Fin 256 → ℤ) (τ : ℕ) (η : ℤ) (hη : 0 ≤ η)
    (hc : ∀ i, |c i| ≤ 1) (hcard : (univ.filter (fun i => c i ≠ 0)).card ≤ τ)
    (hs : ∀ j, |s j| ≤ η) (k : Fin 256) :
    |negacyclicMul256 c s k| ≤ (τ : ℤ) * η := by
  unfold negacyclicMul256
  set term : Fin 256 → ℤ := fun i =>
    if i.val ≤ k.val then c i * s ⟨(k.val - i.val) % 256, Nat.mod_lt _ (by decide)⟩
    else -(c i * s ⟨(256 + k.val - i.val) % 256, Nat.mod_lt _ (by decide)⟩)
  have hzero : ∀ i : Fin 256, c i = 0 → term i = 0 := by
    intro i hi
    simp [term, hi]
  have hterm_le : ∀ i : Fin 256, |term i| ≤ η := by
    intro i
    dsimp only [term]
    split_ifs
    · rw [abs_mul]
      calc |c i| * |s _| ≤ 1 * η := mul_le_mul (hc i) (hs _) (abs_nonneg _) (by norm_num)
        _ = η := one_mul η
    · rw [abs_neg, abs_mul]
      calc |c i| * |s _| ≤ 1 * η := mul_le_mul (hc i) (hs _) (abs_nonneg _) (by norm_num)
        _ = η := one_mul η
  have hsum_eq : ∑ i : Fin 256, term i = ∑ i ∈ univ.filter (fun i => c i ≠ 0), term i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hnot
    simp only [mem_filter, mem_univ, true_and, not_not] at hnot
    exact hzero i hnot
  rw [hsum_eq]
  calc |∑ i ∈ univ.filter (fun i => c i ≠ 0), term i|
      ≤ ∑ i ∈ univ.filter (fun i => c i ≠ 0), |term i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ univ.filter (fun i => c i ≠ 0), η := Finset.sum_le_sum (fun i _ => hterm_le i)
    _ = ((univ.filter (fun i => c i ≠ 0)).card : ℤ) * η := by
        simp
    _ ≤ (τ : ℤ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hη

theorem final_invntt_scale_bound (x : ℤ) (hx1 : -(2 ^ 31) ≤ x) (hx2 : x ≤ 2 ^ 31 - 1) :
    |montMulDSA 41978 x| ≤ 4211197 := by
  have hx : |x| ≤ 2 ^ 31 := by rw [abs_le]; omega
  have hb := montMulDSA_abs_bound 41978 x (2 ^ 31) (by norm_num) hx
  have hstep : (|(41978 : ℤ)| * 2 ^ 31 + 2 ^ 31 * qDSA) / 2 ^ 32 ≤ 4211197 := by decide
  exact le_trans hb hstep

public theorem mldsa_sparse_challenge_exact_recovery_sharp_proof :
    (∀ (q β y z : ℤ), 0 < q → z ≡ y [ZMOD q] → |y| ≤ β → |z| < q - β → z = y ∧ |z| ≤ β) ∧
    (∀ (q β : ℤ), 0 < q → 0 ≤ β → β ≤ q →
      (q - β) ≡ -β [ZMOD q] ∧ |-β| ≤ β ∧ |q - β| = q - β ∧ q - β ≠ -β) ∧
    (∀ (c s : Fin 256 → ℤ) (τ : ℕ) (η : ℤ), 0 ≤ η → (∀ i, |c i| ≤ 1) →
      (univ.filter (fun i => c i ≠ 0)).card ≤ τ → (∀ j, |s j| ≤ η) →
      ∀ k, |negacyclicMul256 c s k| ≤ (τ : ℤ) * η) ∧
    ((41978 : ℤ) * 256 ≡ (2 ^ 64 : ℤ) [ZMOD qDSA] ∧
      (∀ x : ℤ, -(2 ^ 31) ≤ x → x ≤ 2 ^ 31 - 1 → |montMulDSA 41978 x| ≤ 4211197) ∧
      10000 * (4211197 : ℤ) < 5026 * qDSA) ∧
    (∀ (τ : ℕ) (η : ℤ),
      ((τ = 39 ∧ (η = 2 ∨ η = 4096)) ∨ (τ = 49 ∧ (η = 4 ∨ η = 4096)) ∨ (τ = 60 ∧ (η = 2 ∨ η = 4096))) →
      ∀ (c s x : Fin 256 → ℤ), (∀ i, |c i| ≤ 1) → (univ.filter (fun i => c i ≠ 0)).card ≤ τ →
      (∀ j, |s j| ≤ η) → (∀ k, -(2 ^ 31) ≤ x k ∧ x k ≤ 2 ^ 31 - 1) →
      (∀ k, montMulDSA 41978 (x k) ≡ negacyclicMul256 c s k [ZMOD qDSA]) →
      ∀ k, montMulDSA 41978 (x k) = negacyclicMul256 c s k ∧ |montMulDSA 41978 (x k)| ≤ (τ : ℤ) * η) := by
  refine ⟨exact_integer_recovery, ?_, negacyclicMul256_sparse_bound,
    ⟨by decide, final_invntt_scale_bound, by decide⟩, ?_⟩
  · intro q β hq hβ0 hβq
    refine ⟨?_, ?_, ?_, by omega⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    · rw [abs_neg, abs_of_nonneg hβ0]
    · exact abs_of_nonneg (by omega)
  · intro τ η hparam c s x hc hcard hs hx hmod k
    have hη0 : 0 ≤ η := by rcases hparam with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;> norm_num
    have hprod_le : (τ : ℤ) * η ≤ 245760 := by
      rcases hparam with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> norm_num
    have hy : |negacyclicMul256 c s k| ≤ (τ : ℤ) * η :=
      negacyclicMul256_sparse_bound c s τ η hη0 hc hcard hs k
    have hz : |montMulDSA 41978 (x k)| ≤ 4211197 :=
      final_invntt_scale_bound (x k) (hx k).1 (hx k).2
    have hq : qDSA = 8380417 := rfl
    have hlt : |montMulDSA 41978 (x k)| < qDSA - (τ : ℤ) * η := by omega
    exact exact_integer_recovery qDSA ((τ : ℤ) * η) (negacyclicMul256 c s k)
      (montMulDSA 41978 (x k)) (by rw [hq]; norm_num) (hmod k) hy hlt

end NistPQCBounds
