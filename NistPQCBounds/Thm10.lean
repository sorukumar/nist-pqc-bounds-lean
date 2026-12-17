/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import NistPQCBounds.Defs
public import NistPQCBounds.Thm9
import Mathlib.Tactic

namespace NistPQCBounds

open scoped BigOperators
open Finset

/-! ### 1. Exact Centered Binomial Distribution (`CBD_η`) PMF, Symmetry, and Closed-Form MGF -/

theorem cbdProb_nonneg (η : ℕ) (k : Fin (2 * η + 1)) : 0 ≤ cbdProb η k := by
  unfold cbdProb
  positivity

theorem cbdProb_sum_eq_one (η : ℕ) : ∑ k : Fin (2 * η + 1), cbdProb η k = 1 := by
  unfold cbdProb
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => (Nat.choose (2 * η) k : ℚ))]
  have hsum : (∑ k ∈ range (2 * η + 1), (Nat.choose (2 * η) k : ℚ)) = (2 : ℚ) ^ (2 * η) := by
    exact_mod_cast Nat.sum_range_choose (2 * η)
  rw [hsum]
  have h4 : (2 : ℚ) ^ (2 * η) = (4 : ℚ) ^ η := by
    rw [pow_mul]; norm_num
  rw [h4, div_self (by positivity)]

theorem cbdProb_symm (η : ℕ) (k : Fin (2 * η + 1)) :
    cbdProb η ⟨2 * η - k.val, by omega⟩ = cbdProb η k := by
  unfold cbdProb
  have h : Nat.choose (2 * η) (2 * η - k.val) = Nat.choose (2 * η) k.val :=
    Nat.choose_symm (by omega)
  simp [h]

theorem cbd_mgf_closed (η : ℕ) (β : ℚ) (hβ : β ≠ 0) :
    ∑ k : Fin (2 * η + 1), cbdProb η k * β ^ ((k.val : ℤ) - η) =
      ((β + 2 + β⁻¹) / 4) ^ η := by
  unfold cbdProb
  have hrewrite : ∀ k : Fin (2 * η + 1),
      ((Nat.choose (2 * η) k.val : ℚ) / (4 : ℚ) ^ η) * β ^ ((k.val : ℤ) - η) =
        (β ^ (-(η : ℤ)) / (4 : ℚ) ^ η) * (β ^ k.val * (1 : ℚ) ^ (2 * η - k.val) * (Nat.choose (2 * η) k.val : ℚ)) := by
    intro k
    have hzp : β ^ ((k.val : ℤ) - η) = β ^ (-(η : ℤ)) * β ^ k.val := by
      rw [sub_eq_add_neg, add_comm, zpow_add₀ hβ, zpow_natCast]
    rw [hzp, one_pow, mul_one]
    ring
  simp_rw [hrewrite, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => β ^ k * (1 : ℚ) ^ (2 * η - k) * (Nat.choose (2 * η) k : ℚ))]
  rw [← add_pow β 1 (2 * η)]
  have h1 : β ^ (-(η : ℤ)) = (β⁻¹) ^ η := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [h1, pow_mul, div_mul_eq_mul_div, ← mul_pow, ← div_pow]
  congr 1
  field_simp [hβ]
  ring

/-! ### 2. Symmetry of Term A and Term B, and Pure-`ℚ` Chernoff Specialization -/

theorem kemProbA_nonneg (η₁ : ℕ) (x : Fin (2 * η₁ + 1) × Fin (2 * η₁ + 1)) :
    0 ≤ kemProbA η₁ x :=
  mul_nonneg (cbdProb_nonneg η₁ x.1) (cbdProb_nonneg η₁ x.2)

theorem kemProbB_nonneg (η₁ η₂ : ℕ) (x : Fin (2 * η₁ + 1) × Fin (2 * η₂ + 1) × Fin 3329) :
    0 ≤ kemProbB η₁ η₂ x := by
  unfold kemProbB
  exact mul_nonneg (mul_nonneg (cbdProb_nonneg η₁ x.1) (cbdProb_nonneg η₂ x.2.1)) (by norm_num)

theorem kemProbC_nonneg (η₂ : ℕ) (x : Fin (2 * η₂ + 1) × Fin 3329) :
    0 ≤ kemProbC η₂ x := by
  unfold kemProbC
  exact mul_nonneg (cbdProb_nonneg η₂ x.1) (by norm_num)

theorem ratMGF_kemA_symm (η₁ : ℕ) (α : ℚ) :
    ratMGF (kemProbA η₁) (fun x => -kemValA η₁ x) α = ratMGF (kemProbA η₁) (kemValA η₁) α := by
  let σ : Fin (2 * η₁ + 1) × Fin (2 * η₁ + 1) → Fin (2 * η₁ + 1) × Fin (2 * η₁ + 1) :=
    fun x => (⟨2 * η₁ - x.1.val, by omega⟩, x.2)
  apply ratMGF_symm _ _ _ σ
  · intro ⟨a, b⟩
    ext <;> simp [σ]; omega
  · intro ⟨a, b⟩
    unfold kemProbA; dsimp only [σ]
    rw [cbdProb_symm]
  · intro ⟨a, b⟩
    unfold kemValA; dsimp only [σ]
    have h : ((2 * η₁ - a.val : ℕ) : ℤ) = 2 * (η₁ : ℤ) - (a.val : ℤ) := by omega
    rw [h]; ring

theorem ratMGF_kemB_symm (η₁ η₂ d_u : ℕ) (α : ℚ) :
    ratMGF (kemProbB η₁ η₂) (fun x => -kemValB η₁ η₂ d_u x) α =
      ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α := by
  let σ : Fin (2 * η₁ + 1) × Fin (2 * η₂ + 1) × Fin 3329 →
      Fin (2 * η₁ + 1) × Fin (2 * η₂ + 1) × Fin 3329 :=
    fun x => (⟨2 * η₁ - x.1.val, by omega⟩, x.2)
  apply ratMGF_symm _ _ _ σ
  · intro ⟨a, b, c⟩
    ext <;> simp [σ]; omega
  · intro ⟨a, b, c⟩
    unfold kemProbB; dsimp only [σ]
    rw [cbdProb_symm]
  · intro ⟨a, b, c⟩
    unfold kemValB; dsimp only [σ]
    have h : ((2 * η₁ - a.val : ℕ) : ℤ) = 2 * (η₁ : ℤ) - (a.val : ℤ) := by omega
    rw [h]; ring

theorem mlkem_single_coeff_chernoff (k η₁ η₂ d_u d_v T : ℕ) (α : ℚ) (hα : 1 < α) :
    mlkemCoeffFailProb k η₁ η₂ d_u d_v T ≤
      α ^ (-(T : ℤ)) *
        ((ratMGF (kemProbA η₁) (kemValA η₁) α) ^ (256 * k) *
          (ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k) *
          (ratMGF (kemProbC η₂) (kemValC η₂ d_v) α +
            ratMGF (kemProbC η₂) (fun x => -kemValC η₂ d_v x) α)) := by
  have hα0 : 0 < α := by linarith
  have hαne : α ≠ 0 := ne_of_gt hα0
  set ΩA := Fin (2 * η₁ + 1) × Fin (2 * η₁ + 1)
  set ΩB := Fin (2 * η₁ + 1) × Fin (2 * η₂ + 1) × Fin 3329
  set ΩC := Fin (2 * η₂ + 1) × Fin 3329
  let PA : (Fin (256 * k) → ΩA) → ℚ := fun f => ∏ i, kemProbA η₁ (f i)
  let PB : (Fin (256 * k) → ΩB) → ℚ := fun f => ∏ i, kemProbB η₁ η₂ (f i)
  let PC : ΩC → ℚ := kemProbC η₂
  let SA : (Fin (256 * k) → ΩA) → ℤ := fun f => ∑ i, kemValA η₁ (f i)
  let SB : (Fin (256 * k) → ΩB) → ℤ := fun f => ∑ i, kemValB η₁ η₂ d_u (f i)
  let SC : ΩC → ℤ := kemValC η₂ d_v
  have hPA_nn : ∀ a, 0 ≤ PA a := fun a => Finset.prod_nonneg (fun i _ => kemProbA_nonneg η₁ (a i))
  have hPB_nn : ∀ b, 0 ≤ PB b := fun b => Finset.prod_nonneg (fun i _ => kemProbB_nonneg η₁ η₂ (b i))
  have hPC_nn : ∀ c, 0 ≤ PC c := fun c => kemProbC_nonneg η₂ c
  have hfac_pos :
      ∑ ω : (Fin (256 * k) → ΩA) × (Fin (256 * k) → ΩB) × ΩC,
          (PA ω.1 * PB ω.2.1 * PC ω.2.2) * α ^ (SA ω.1 + SB ω.2.1 + SC ω.2.2) =
        (ratMGF (kemProbA η₁) (kemValA η₁) α) ^ (256 * k) *
        (ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k) *
        ratMGF (kemProbC η₂) (kemValC η₂ d_v) α := by
    have hsplit : ∀ ω : (Fin (256 * k) → ΩA) × (Fin (256 * k) → ΩB) × ΩC,
        (PA ω.1 * PB ω.2.1 * PC ω.2.2) * α ^ (SA ω.1 + SB ω.2.1 + SC ω.2.2) =
          (PA ω.1 * α ^ (SA ω.1)) * ((PB ω.2.1 * α ^ (SB ω.2.1)) * (PC ω.2.2 * α ^ (SC ω.2.2))) := by
      intro ω
      rw [zpow_add₀ hαne, zpow_add₀ hαne]; ring
    simp_rw [hsplit, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    have hA : ∑ a : Fin (256 * k) → ΩA, PA a * α ^ (SA a) =
        (ratMGF (kemProbA η₁) (kemValA η₁) α) ^ (256 * k) := by
      have h := mgf_factorization (n := 256 * k) (Ω := fun _ => ΩA)
        (fun _ => kemProbA η₁) (fun _ => kemValA η₁) α hαne
      simpa [PA, SA, prodProb, indSum, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
    have hB : ∑ b : Fin (256 * k) → ΩB, PB b * α ^ (SB b) =
        (ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k) := by
      have h := mgf_factorization (n := 256 * k) (Ω := fun _ => ΩB)
        (fun _ => kemProbB η₁ η₂) (fun _ => kemValB η₁ η₂ d_u) α hαne
      simpa [PB, SB, prodProb, indSum, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
    have hC : ∑ c : ΩC, PC c * α ^ (SC c) = ratMGF (kemProbC η₂) (kemValC η₂ d_v) α := rfl
    rw [hA, hB, hC, mul_assoc]
  have hfac_neg :
      ∑ ω : (Fin (256 * k) → ΩA) × (Fin (256 * k) → ΩB) × ΩC,
          (PA ω.1 * PB ω.2.1 * PC ω.2.2) * α ^ (-(SA ω.1 + SB ω.2.1 + SC ω.2.2)) =
        (ratMGF (kemProbA η₁) (kemValA η₁) α) ^ (256 * k) *
        (ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k) *
        ratMGF (kemProbC η₂) (fun x => -kemValC η₂ d_v x) α := by
    have hsplit : ∀ ω : (Fin (256 * k) → ΩA) × (Fin (256 * k) → ΩB) × ΩC,
        (PA ω.1 * PB ω.2.1 * PC ω.2.2) * α ^ (-(SA ω.1 + SB ω.2.1 + SC ω.2.2)) =
          (PA ω.1 * α ^ (-SA ω.1)) * ((PB ω.2.1 * α ^ (-SB ω.2.1)) * (PC ω.2.2 * α ^ (-SC ω.2.2))) := by
      intro ω
      have : -(SA ω.1 + SB ω.2.1 + SC ω.2.2) = (-SA ω.1 + -SB ω.2.1) + -SC ω.2.2 := by ring
      rw [this, zpow_add₀ hαne, zpow_add₀ hαne]; ring
    simp_rw [hsplit, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    have hA : ∑ a : Fin (256 * k) → ΩA, PA a * α ^ (-SA a) =
        (ratMGF (kemProbA η₁) (kemValA η₁) α) ^ (256 * k) := by
      have h := mgf_factorization (n := 256 * k) (Ω := fun _ => ΩA)
        (fun _ => kemProbA η₁) (fun _ x => -kemValA η₁ x) α hαne
      have hEq : (∑ a : Fin (256 * k) → ΩA, PA a * α ^ (-SA a)) =
          ∑ ω : (i : Fin (256 * k)) → (fun _ => ΩA) i,
            prodProb (fun _ => kemProbA η₁) ω * α ^ (indSum (fun _ x => -kemValA η₁ x) ω) := by
        apply Finset.sum_congr rfl
        intro a _
        congr 2
        unfold indSum; dsimp only [SA]
        exact (Finset.sum_neg_distrib (f := fun i => kemValA η₁ (a i))).symm
      rw [hEq, h]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ratMGF_kemA_symm]
    have hB : ∑ b : Fin (256 * k) → ΩB, PB b * α ^ (-SB b) =
        (ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k) := by
      have h := mgf_factorization (n := 256 * k) (Ω := fun _ => ΩB)
        (fun _ => kemProbB η₁ η₂) (fun _ x => -kemValB η₁ η₂ d_u x) α hαne
      have hEq : (∑ b : Fin (256 * k) → ΩB, PB b * α ^ (-SB b)) =
          ∑ ω : (i : Fin (256 * k)) → (fun _ => ΩB) i,
            prodProb (fun _ => kemProbB η₁ η₂) ω * α ^ (indSum (fun _ x => -kemValB η₁ η₂ d_u x) ω) := by
        apply Finset.sum_congr rfl
        intro b _
        congr 2
        unfold indSum; dsimp only [SB]
        exact (Finset.sum_neg_distrib (f := fun i => kemValB η₁ η₂ d_u (b i))).symm
      rw [hEq, h]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ratMGF_kemB_symm]
    have hC : ∑ c : ΩC, PC c * α ^ (-SC c) = ratMGF (kemProbC η₂) (fun x => -kemValC η₂ d_v x) α := rfl
    rw [hA, hB, hC, mul_assoc]
  let P : (Fin (256 * k) → ΩA) × (Fin (256 * k) → ΩB) × ΩC → ℚ := fun ω => PA ω.1 * PB ω.2.1 * PC ω.2.2
  let S : (Fin (256 * k) → ΩA) × (Fin (256 * k) → ΩB) × ΩC → ℤ := fun ω => SA ω.1 + SB ω.2.1 + SC ω.2.2
  have hP_nn : ∀ ω, 0 ≤ P ω := fun ω => mul_nonneg (mul_nonneg (hPA_nn _) (hPB_nn _)) (hPC_nn _)
  have hmarkov : ∀ (fS : _ → ℤ),
      α ^ (T : ℤ) * ∑ ω ∈ univ.filter (fun ω => (T : ℤ) ≤ fS ω), P ω ≤
        ∑ ω, P ω * α ^ (fS ω) := by
    intro fS
    rw [Finset.mul_sum]
    calc ∑ ω ∈ univ.filter (fun ω => (T : ℤ) ≤ fS ω), α ^ (T : ℤ) * P ω
        ≤ ∑ ω ∈ univ.filter (fun ω => (T : ℤ) ≤ fS ω), P ω * α ^ (fS ω) := by
          apply Finset.sum_le_sum
          intro ω hω
          simp only [mem_filter, mem_univ, true_and] at hω
          rw [mul_comm (α ^ (T : ℤ))]
          exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (le_of_lt hα) hω) (hP_nn ω)
      _ ≤ ∑ ω, P ω * α ^ (fS ω) :=
          Finset.sum_le_univ_sum_of_nonneg (fun ω => mul_nonneg (hP_nn ω) (le_of_lt (zpow_pos hα0 _)))
  classical
  set A := univ.filter (fun ω => (T : ℤ) ≤ |S ω|)
  set B := univ.filter (fun ω => (T : ℤ) ≤ S ω)
  set C := univ.filter (fun ω => (T : ℤ) ≤ -S ω)
  have hsub : A ⊆ B ∪ C := by
    intro ω hω
    simp only [A, B, C, mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    exact le_abs.mp hω
  have hsum_le : α ^ (T : ℤ) * ∑ ω ∈ A, P ω ≤
      (ratMGF (kemProbA η₁) (kemValA η₁) α) ^ (256 * k) *
      (ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k) *
      (ratMGF (kemProbC η₂) (kemValC η₂ d_v) α +
        ratMGF (kemProbC η₂) (fun x => -kemValC η₂ d_v x) α) := by
    have hA_le : ∑ ω ∈ A, P ω ≤ (∑ ω ∈ B, P ω) + (∑ ω ∈ C, P ω) := by
      calc ∑ ω ∈ A, P ω
          ≤ ∑ ω ∈ B ∪ C, P ω := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hP_nn ω)
        _ ≤ (∑ ω ∈ B, P ω) + (∑ ω ∈ C, P ω) := by
            have h := Finset.sum_union_inter (s₁ := B) (s₂ := C) (f := P)
            have hnn : 0 ≤ ∑ ω ∈ B ∩ C, P ω := Finset.sum_nonneg (fun ω _ => hP_nn ω)
            linarith
    calc α ^ (T : ℤ) * ∑ ω ∈ A, P ω
        ≤ α ^ (T : ℤ) * ((∑ ω ∈ B, P ω) + (∑ ω ∈ C, P ω)) :=
          mul_le_mul_of_nonneg_left hA_le (le_of_lt (zpow_pos hα0 _))
      _ = α ^ (T : ℤ) * (∑ ω ∈ B, P ω) + α ^ (T : ℤ) * (∑ ω ∈ C, P ω) := by ring
      _ ≤ (∑ ω, P ω * α ^ (S ω)) + (∑ ω, P ω * α ^ (-S ω)) :=
          add_le_add (hmarkov S) (hmarkov (fun ω => -S ω))
      _ = _ := by rw [hfac_pos, hfac_neg]; ring
  have hinv_pos : 0 ≤ α ^ (-(T : ℤ)) := le_of_lt (zpow_pos hα0 _)
  have hmul := mul_le_mul_of_nonneg_left hsum_le hinv_pos
  have hcancel : α ^ (-(T : ℤ)) * (α ^ (T : ℤ) * ∑ ω ∈ A, P ω) = ∑ ω ∈ A, P ω := by
    rw [← mul_assoc, ← zpow_add₀ hαne, neg_add_cancel, zpow_zero, one_mul]
  rw [hcancel] at hmul
  exact hmul

/-! ### 3. Algebraic Compression-Error Histograms (`d = 4, 5, 10, 11`, Zero `Fin 3329` Enumeration) -/

theorem compressKEM_lt (d : ℕ) (x : ℤ) : compressKEM d x < 2 ^ d := by
  unfold compressKEM
  have h2pos : (0 : ℤ) < 2 ^ d := by positivity
  have h1 : 0 ≤ (((2 ^ d : ℤ) * (x % qKEM) + 1664) / qKEM) % (2 ^ d : ℤ) :=
    Int.emod_nonneg _ (ne_of_gt h2pos)
  have h2 : (((2 ^ d : ℤ) * (x % qKEM) + 1664) / qKEM) % (2 ^ d : ℤ) < 2 ^ d :=
    Int.emod_lt_of_pos _ h2pos
  zify
  rw [Int.toNat_of_nonneg h1]
  exact h2

theorem compressErrKEM_modEq (d : ℕ) (x : ℤ) :
    compressErrKEM d x ≡ decompressKEM d (compressKEM d x) - x [ZMOD qKEM] := by
  unfold compressErrKEM; dsimp only
  split_ifs
  · exact Int.mod_modEq _ _
  · rw [Int.modEq_iff_dvd]
    rcases Int.modEq_iff_dvd.mp (Int.mod_modEq (decompressKEM d (compressKEM d x) - x) qKEM) with ⟨c, hc⟩
    exact ⟨c + 1, by linarith⟩

theorem compressErrKEM_fibers_le (d : ℕ) (e : ℤ) :
    (univ.filter (fun x : Fin 3329 => compressErrKEM d x.val = e)).card ≤ 2 ^ d := by
  let f : Fin 3329 → Fin (2 ^ d) := fun x => ⟨compressKEM d x.val, compressKEM_lt d x.val⟩
  have hinj : Set.InjOn f (univ.filter (fun x : Fin 3329 => compressErrKEM d x.val = e)) := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx₁ hx₂
    have hy : compressKEM d x₁.val = compressKEM d x₂.val := congrArg Fin.val hfeq
    have hm1 := compressErrKEM_modEq d x₁.val
    have hm2 := compressErrKEM_modEq d x₂.val
    rw [hx₁] at hm1; rw [hx₂, ← hy] at hm2
    have hdiff : (x₁.val : ℤ) ≡ (x₂.val : ℤ) [ZMOD qKEM] := by
      have h12 : decompressKEM d (compressKEM d x₁.val) - x₁.val ≡
          decompressKEM d (compressKEM d x₁.val) - x₂.val [ZMOD qKEM] := hm1.symm.trans hm2
      rw [Int.modEq_iff_dvd] at h12 ⊢
      rcases h12 with ⟨c, hc⟩
      exact ⟨-c, by linarith⟩
    have hq : qKEM = 3329 := rfl
    rw [hq, Int.modEq_iff_dvd] at hdiff
    rcases hdiff with ⟨c, hc⟩
    have h1 := x₁.isLt; have h2 := x₂.isLt
    have hc0 : c = 0 := by nlinarith
    subst hc0
    exact Fin.ext (by omega)
  calc (univ.filter (fun x : Fin 3329 => compressErrKEM d x.val = e)).card
      ≤ (univ : Finset (Fin (2 ^ d))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
    _ = 2 ^ d := by simp

theorem compressErrKEM_bound_aux (d B : ℕ) (hd : 1 ≤ d)
    (hB' : (3328 : ℤ) < (2 * (B : ℤ) + 1) * 2 ^ d)
    (hB : B ≤ 1664)
    (x : Fin 3329) : |compressErrKEM d x.val| ≤ B := by
  have hx0 : (0 : ℤ) ≤ x.val := Nat.cast_nonneg _
  have hxq : (x.val : ℤ) < 3329 := by exact_mod_cast x.isLt
  have hq : qKEM = 3329 := rfl
  have h2d : (2 ^ d : ℤ) = 2 * (2 ^ (d - 1) : ℤ) := by
    cases d with
    | zero => omega
    | succ d' => simp [pow_succ]; ring
  have h2pos : (0 : ℤ) < 2 ^ (d - 1) := by positivity
  have h2dpos : (0 : ℤ) < 2 ^ d := by positivity
  unfold compressErrKEM compressKEM decompressKEM
  have hd0 : d ≠ 0 := by omega
  simp only [hd0, ↓reduceIte, hq]
  rw [Int.emod_eq_of_lt hx0 hxq]
  set qv : ℤ := ((2 ^ d : ℤ) * x.val + 1664) / 3329
  have hqv_lo : 3329 * qv ≤ (2 ^ d : ℤ) * x.val + 1664 := by omega
  have hqv_hi : (2 ^ d : ℤ) * x.val + 1664 < 3329 * (qv + 1) := by omega
  have hqv_nn : 0 ≤ qv := Int.ediv_nonneg (by positivity) (by norm_num)
  have hqv_le : qv ≤ 2 ^ d := by nlinarith
  by_cases hwrap : qv = 2 ^ d
  · rw [hwrap, Int.emod_self]
    simp only [Int.toNat_zero, Nat.cast_zero, mul_zero, zero_add]
    have hdiv0 : (2 ^ (d - 1) : ℤ) / (2 ^ d : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hdiv0, zero_sub]
    have hne : (x.val : ℤ) ≠ 0 := by nlinarith
    have hneg : (-x.val : ℤ) % 3329 = 3329 - x.val := by
      have h1 := Int.add_emod_right (-x.val : ℤ) 3329
      rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
      ring
    rw [hneg]
    have hdist : 3329 - (x.val : ℤ) ≤ B := by
      have : (2 ^ d : ℤ) * (3329 - x.val) ≤ 1664 := by nlinarith
      have : 2 * (2 ^ d : ℤ) * (3329 - x.val) ≤ 3328 := by linarith
      nlinarith
    split_ifs <;> rw [abs_le] <;> omega
  · have hqv_lt : qv < 2 ^ d := by omega
    rw [Int.emod_eq_of_lt hqv_nn hqv_lt, Int.toNat_of_nonneg hqv_nn]
    set xHat : ℤ := (3329 * qv + 2 ^ (d - 1)) / 2 ^ d
    have hxHat_lo : (2 ^ d : ℤ) * xHat ≤ 3329 * qv + 2 ^ (d - 1) := by
      have := Int.ediv_mul_le (3329 * qv + 2 ^ (d - 1)) (ne_of_gt h2dpos)
      linarith
    have hxHat_hi : 3329 * qv + 2 ^ (d - 1) < (2 ^ d : ℤ) * (xHat + 1) := by
      have hdiv := Int.mul_ediv_add_emod (3329 * qv + 2 ^ (d - 1)) (2 ^ d : ℤ)
      have hmod := Int.emod_lt_of_pos (3329 * qv + 2 ^ (d - 1)) h2dpos
      linarith
    have hdiff_hi : xHat - x.val ≤ B := by
      have h2m : (2 ^ d : ℤ) * (xHat - x.val) ≤ 1664 + 2 ^ (d - 1) := by linarith
      nlinarith
    have hdiff_lo : -(B : ℤ) ≤ xHat - x.val := by
      have h2m : (2 ^ d : ℤ) * (x.val - xHat) < 1665 + 2 ^ (d - 1) := by linarith
      nlinarith
    by_cases hge : 0 ≤ xHat - x.val
    · rw [Int.emod_eq_of_lt hge (by omega)]
      split_ifs <;> rw [abs_le] <;> omega
    · have hmod : (xHat - x.val) % 3329 = xHat - x.val + 3329 := by
        have := Int.add_emod_right (xHat - x.val) 3329
        rw [← this]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]
      split_ifs <;> rw [abs_le] <;> omega

theorem compressErrKEM_4_bound (x : Fin 3329) : |compressErrKEM 4 x.val| ≤ 104 :=
  compressErrKEM_bound_aux 4 104 (by norm_num) (by norm_num) (by norm_num) x

theorem compressErrKEM_5_bound (x : Fin 3329) : |compressErrKEM 5 x.val| ≤ 52 :=
  compressErrKEM_bound_aux 5 52 (by norm_num) (by norm_num) (by norm_num) x

theorem compressErrKEM_10_bound (x : Fin 3329) : |compressErrKEM 10 x.val| ≤ 2 :=
  compressErrKEM_bound_aux 10 2 (by norm_num) (by norm_num) (by norm_num) x

theorem compressErrKEM_11_bound (x : Fin 3329) : |compressErrKEM 11 x.val| ≤ 1 :=
  compressErrKEM_bound_aux 11 1 (by norm_num) (by norm_num) (by norm_num) x

theorem compressKEM_decompress_shift_10 (y : Fin 1024) (e : ℤ) (he : e = -1 ∨ e = 0 ∨ e = 1) :
    compressKEM 10 (decompressKEM 10 y.val - e) = y.val ∧
    compressErrKEM 10 (((decompressKEM 10 y.val - e) % 3329).toNat : ℤ) = e := by
  have hy0 : (0 : ℤ) ≤ y.val := Nat.cast_nonneg _
  have hy1 : (y.val : ℤ) < 1024 := by exact_mod_cast y.isLt
  have hq : qKEM = 3329 := rfl
  set xHat : ℤ := decompressKEM 10 y.val
  have hxHat_def : xHat = (3329 * (y.val : ℤ) + 512) / 1024 := by
    unfold xHat decompressKEM; simp [hq]
  have hxHat_lo : 1024 * xHat ≤ 3329 * (y.val : ℤ) + 512 := by omega
  have hxHat_hi : 3329 * (y.val : ℤ) + 512 < 1024 * (xHat + 1) := by omega
  have hxHat_rng : 0 ≤ xHat ∧ xHat ≤ 3326 := by omega
  have hcomp : compressKEM 10 (xHat - e) = y.val := by
    unfold compressKEM; simp only [hq]
    by_cases hneg : xHat - e < 0
    · have hyz : y.val = 0 := by omega
      have hx0 : xHat = 0 := by omega
      have he1 : e = 1 := by omega
      rw [hx0, he1, hyz]; decide
    · have hmod : (xHat - e) % 3329 = xHat - e := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]
      have hdiv : ((2 ^ 10 : ℤ) * (xHat - e) + 1664) / 3329 = y.val := by
        rcases he with rfl | rfl | rfl <;> omega
      rw [hdiv, Int.emod_eq_of_lt hy0 (by omega)]
      exact Int.toNat_natCast y.val
  refine ⟨hcomp, ?_⟩
  have hmod_nn : 0 ≤ (xHat - e) % 3329 := Int.emod_nonneg _ (by norm_num)
  have hcast : (((xHat - e) % 3329).toNat : ℤ) = (xHat - e) % 3329 := Int.toNat_of_nonneg hmod_nn
  rw [hcast]
  have hcomp_mod : compressKEM 10 ((xHat - e) % 3329) = y.val := by
    unfold compressKEM at hcomp ⊢
    simp only [hq, Int.emod_emod] at hcomp ⊢
    exact hcomp
  unfold compressErrKEM
  rw [hcomp_mod, hq]
  have hsub : (decompressKEM 10 y.val - (xHat - e) % 3329) % 3329 = e % 3329 := by
    change (xHat - (xHat - e) % 3329) % 3329 = e % 3329
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    congr 1; ring
  rw [hsub]
  rcases he with rfl | rfl | rfl <;> decide

theorem compressErrKEM_10_card (e : ℤ) (he : e = -1 ∨ e = 0 ∨ e = 1) :
    (univ.filter (fun x : Fin 3329 => compressErrKEM 10 x.val = e)).card = 1024 := by
  apply le_antisymm
  · simpa using compressErrKEM_fibers_le 10 e
  · let g : Fin 1024 → Fin 3329 := fun y =>
      ⟨((decompressKEM 10 y.val - e) % 3329).toNat, by
        have h1 : 0 ≤ (decompressKEM 10 y.val - e) % 3329 := Int.emod_nonneg _ (by norm_num)
        have h2 : (decompressKEM 10 y.val - e) % 3329 < 3329 := Int.emod_lt_of_pos _ (by norm_num)
        omega⟩
    have hmaps : ∀ y ∈ (univ : Finset (Fin 1024)),
        g y ∈ univ.filter (fun x : Fin 3329 => compressErrKEM 10 x.val = e) := by
      intro y _
      simp only [mem_filter, mem_univ, true_and]
      exact (compressKEM_decompress_shift_10 y e he).2
    have hinj : Set.InjOn g (univ : Finset (Fin 1024)) := by
      intro y₁ _ y₂ _ hEq
      have hv : (g y₁).val = (g y₂).val := congrArg Fin.val hEq
      have hc1 := (compressKEM_decompress_shift_10 y₁ e he).1
      have hc2 := (compressKEM_decompress_shift_10 y₂ e he).1
      have h1 : compressKEM 10 ((g y₁).val : ℤ) = y₁.val := by
        have hnn : 0 ≤ (decompressKEM 10 y₁.val - e) % 3329 := Int.emod_nonneg _ (by norm_num)
        have hcast : ((g y₁).val : ℤ) = (decompressKEM 10 y₁.val - e) % 3329 := Int.toNat_of_nonneg hnn
        rw [hcast]
        unfold compressKEM at hc1 ⊢; simp only [qKEM, Int.emod_emod] at hc1 ⊢; exact hc1
      have h2 : compressKEM 10 ((g y₂).val : ℤ) = y₂.val := by
        have hnn : 0 ≤ (decompressKEM 10 y₂.val - e) % 3329 := Int.emod_nonneg _ (by norm_num)
        have hcast : ((g y₂).val : ℤ) = (decompressKEM 10 y₂.val - e) % 3329 := Int.toNat_of_nonneg hnn
        rw [hcast]
        unfold compressKEM at hc2 ⊢; simp only [qKEM, Int.emod_emod] at hc2 ⊢; exact hc2
      exact Fin.ext (by rw [← h1, hv, h2])
    calc 1024 = (univ : Finset (Fin 1024)).card := by simp
      _ ≤ (univ.filter (fun x : Fin 3329 => compressErrKEM 10 x.val = e)).card :=
        Finset.card_le_card_of_injOn g hmaps hinj

theorem compressKEM_decompress_11 (y : Fin 2048) :
    compressKEM 11 (decompressKEM 11 y.val) = y.val ∧
    0 ≤ decompressKEM 11 y.val ∧ decompressKEM 11 y.val < 3329 ∧
    compressErrKEM 11 (decompressKEM 11 y.val) = 0 := by
  have hy0 : (0 : ℤ) ≤ y.val := Nat.cast_nonneg _
  have hy1 : (y.val : ℤ) < 2048 := by exact_mod_cast y.isLt
  have hq : qKEM = 3329 := rfl
  set xHat : ℤ := decompressKEM 11 y.val
  have hxHat_def : xHat = (3329 * (y.val : ℤ) + 1024) / 2048 := by
    unfold xHat decompressKEM; simp [hq]
  have hxHat_lo : 2048 * xHat ≤ 3329 * (y.val : ℤ) + 1024 := by omega
  have hxHat_hi : 3329 * (y.val : ℤ) + 1024 < 2048 * (xHat + 1) := by omega
  have hxHat_rng : 0 ≤ xHat ∧ xHat < 3329 := by omega
  have hcomp : compressKEM 11 xHat = y.val := by
    unfold compressKEM; simp only [hq]
    rw [Int.emod_eq_of_lt hxHat_rng.1 hxHat_rng.2]
    have hdiv : ((2 ^ 11 : ℤ) * xHat + 1664) / 3329 = y.val := by omega
    rw [hdiv, Int.emod_eq_of_lt hy0 (by omega)]
    exact Int.toNat_natCast y.val
  refine ⟨hcomp, hxHat_rng.1, hxHat_rng.2, ?_⟩
  unfold compressErrKEM
  rw [hcomp]
  change (if (xHat - xHat) % qKEM ≤ 1664 then (xHat - xHat) % qKEM else (xHat - xHat) % qKEM - qKEM) = 0
  simp

theorem compressErrKEM_11_card_0 :
    (univ.filter (fun x : Fin 3329 => compressErrKEM 11 x.val = 0)).card = 2048 := by
  apply le_antisymm
  · simpa using compressErrKEM_fibers_le 11 0
  · let g : Fin 2048 → Fin 3329 := fun y =>
      ⟨(decompressKEM 11 y.val).toNat, by
        have h := compressKEM_decompress_11 y
        omega⟩
    have hmaps : ∀ y ∈ (univ : Finset (Fin 2048)),
        g y ∈ univ.filter (fun x : Fin 3329 => compressErrKEM 11 x.val = 0) := by
      intro y _
      simp only [mem_filter, mem_univ, true_and]
      have h := compressKEM_decompress_11 y
      have hcast : ((g y).val : ℤ) = decompressKEM 11 y.val := Int.toNat_of_nonneg h.2.1
      rw [hcast]; exact h.2.2.2
    have hinj : Set.InjOn g (univ : Finset (Fin 2048)) := by
      intro y₁ _ y₂ _ hEq
      have hv : (g y₁).val = (g y₂).val := congrArg Fin.val hEq
      have h1 := compressKEM_decompress_11 y₁
      have h2 := compressKEM_decompress_11 y₂
      have hc1 : ((g y₁).val : ℤ) = decompressKEM 11 y₁.val := Int.toNat_of_nonneg h1.2.1
      have hc2 : ((g y₂).val : ℤ) = decompressKEM 11 y₂.val := Int.toNat_of_nonneg h2.2.1
      have heq : decompressKEM 11 y₁.val = decompressKEM 11 y₂.val := by
        rw [← hc1, ← hc2, hv]
      exact Fin.ext (by rw [← h1.1, heq, h2.1])
    calc 2048 = (univ : Finset (Fin 2048)).card := by simp
      _ ≤ (univ.filter (fun x : Fin 3329 => compressErrKEM 11 x.val = 0)).card :=
        Finset.card_le_card_of_injOn g hmaps hinj

/-! ### 4. Reduced Closed Forms for `ratMGF` of Terms A, B, and C -/

theorem ratMGF_kemA_closed (η₁ : ℕ) (α : ℚ) (hα : α ≠ 0) :
    ratMGF (kemProbA η₁) (kemValA η₁) α =
      ∑ a : Fin (2 * η₁ + 1), cbdProb η₁ a *
        (((α ^ ((a.val : ℤ) - η₁) + 2 + (α ^ ((a.val : ℤ) - η₁))⁻¹) / 4) ^ η₁) := by
  unfold ratMGF kemProbA kemValA
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have h1 : ∀ b : Fin (2 * η₁ + 1),
      cbdProb η₁ a * cbdProb η₁ b * α ^ (((a.val : ℤ) - η₁) * ((b.val : ℤ) - η₁)) =
        cbdProb η₁ a * (cbdProb η₁ b * (α ^ ((a.val : ℤ) - η₁)) ^ ((b.val : ℤ) - η₁)) := by
    intro b; rw [zpow_mul]; ring
  simp_rw [h1, ← Finset.mul_sum]
  rw [cbd_mgf_closed η₁ (α ^ ((a.val : ℤ) - η₁)) (zpow_ne_zero _ hα)]

def kemBFiber (η₁ η₂ : ℕ) (α : ℚ) (c : ℤ) : ℚ :=
  ∑ a : Fin (2 * η₁ + 1), cbdProb η₁ a *
    (((α ^ (-((a.val : ℤ) - η₁)) + 2 + (α ^ (-((a.val : ℤ) - η₁)))⁻¹) / 4) ^ η₂) *
    α ^ (-((a.val : ℤ) - η₁) * c)

theorem kemBFiber_neg (η₁ η₂ : ℕ) (α : ℚ) (c : ℤ) :
    kemBFiber η₁ η₂ α (-c) = kemBFiber η₁ η₂ α c := by
  unfold kemBFiber
  let σ : Fin (2 * η₁ + 1) → Fin (2 * η₁ + 1) := fun a => ⟨2 * η₁ - a.val, by omega⟩
  have hσ : Function.Involutive σ := fun a => by ext; simp [σ]; omega
  let F : Fin (2 * η₁ + 1) → ℚ := fun a =>
    cbdProb η₁ a * (((α ^ (-((a.val : ℤ) - η₁)) + 2 + (α ^ (-((a.val : ℤ) - η₁)))⁻¹) / 4) ^ η₂) *
      α ^ (-((a.val : ℤ) - η₁) * c)
  have hterm : ∀ a : Fin (2 * η₁ + 1),
      cbdProb η₁ a * (((α ^ (-((a.val : ℤ) - η₁)) + 2 + (α ^ (-((a.val : ℤ) - η₁)))⁻¹) / 4) ^ η₂) *
        α ^ (-((a.val : ℤ) - η₁) * (-c)) = F (σ a) := by
    intro a
    dsimp only [F]
    rw [cbdProb_symm]
    have hval : -(((σ a).val : ℤ) - η₁) = ((a.val : ℤ) - η₁) := by
      dsimp only [σ]; omega
    rw [hval]
    have hinv : α ^ (-((a.val : ℤ) - η₁)) = (α ^ ((a.val : ℤ) - η₁))⁻¹ := zpow_neg _ _
    rw [hinv, inv_inv]
    have hexp : -((a.val : ℤ) - η₁) * -c = ((a.val : ℤ) - η₁) * c := by ring
    rw [hexp]
    congr 2; ring
  simp_rw [hterm]
  exact Equiv.sum_comp (hσ.toPerm σ) F

theorem ratMGF_kemB_fiber (η₁ η₂ d_u : ℕ) (α : ℚ) (hα : α ≠ 0) :
    ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α =
      (1 / 3329 : ℚ) * ∑ x : Fin 3329, kemBFiber η₁ η₂ α (compressErrKEM d_u x.val) := by
  unfold ratMGF kemProbB kemValB
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin (2 * η₁ + 1),
      ∑ b : Fin (2 * η₂ + 1), ∑ x : Fin 3329,
        cbdProb η₁ a * cbdProb η₂ b * (1 / 3329 : ℚ) *
          α ^ (-(((a.val : ℤ) - η₁) * (((b.val : ℤ) - η₂) + compressErrKEM d_u x.val))) =
      (1 / 3329 : ℚ) * ∑ x : Fin 3329,
        cbdProb η₁ a *
          (((α ^ (-((a.val : ℤ) - η₁)) + 2 + (α ^ (-((a.val : ℤ) - η₁)))⁻¹) / 4) ^ η₂) *
          α ^ (-((a.val : ℤ) - η₁) * compressErrKEM d_u x.val) := by
    intro a
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hterm : ∀ b : Fin (2 * η₂ + 1),
        cbdProb η₁ a * cbdProb η₂ b * (1 / 3329 : ℚ) *
          α ^ (-(((a.val : ℤ) - η₁) * (((b.val : ℤ) - η₂) + compressErrKEM d_u x.val))) =
        (1 / 3329 : ℚ) * cbdProb η₁ a * α ^ (-((a.val : ℤ) - η₁) * compressErrKEM d_u x.val) *
          (cbdProb η₂ b * (α ^ (-((a.val : ℤ) - η₁))) ^ ((b.val : ℤ) - η₂)) := by
      intro b
      have hexp : -(((a.val : ℤ) - η₁) * (((b.val : ℤ) - η₂) + compressErrKEM d_u x.val)) =
          -((a.val : ℤ) - η₁) * ((b.val : ℤ) - η₂) + -((a.val : ℤ) - η₁) * compressErrKEM d_u x.val := by ring
      rw [hexp, zpow_add₀ hα, zpow_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [cbd_mgf_closed η₂ (α ^ (-((a.val : ℤ) - η₁))) (zpow_ne_zero _ hα)]
    ring
  simp_rw [hinner]
  rw [← Finset.mul_sum, Finset.sum_comm]
  rfl

theorem ratMGF_kemB_d10 (η₁ η₂ : ℕ) (α : ℚ) (hα : α ≠ 0) :
    ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ 10) α =
      (1 / 3329 : ℚ) *
        (1024 * kemBFiber η₁ η₂ α 0 + 2048 * kemBFiber η₁ η₂ α 1 + 257 * kemBFiber η₁ η₂ α 2) := by
  rw [ratMGF_kemB_fiber η₁ η₂ 10 α hα]
  apply congrArg ((1 / 3329 : ℚ) * ·)
  have hmaps : ∀ x ∈ (univ : Finset (Fin 3329)),
      compressErrKEM 10 x.val ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    intro x _
    have hb := compressErrKEM_10_bound x
    rw [abs_le] at hb
    simp only [mem_insert, mem_singleton]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ e : ℤ, ∑ x ∈ univ.filter (fun x : Fin 3329 => compressErrKEM 10 x.val = e),
      kemBFiber η₁ η₂ α (compressErrKEM 10 x.val) =
      ((univ.filter (fun x : Fin 3329 => compressErrKEM 10 x.val = e)).card : ℚ) * kemBFiber η₁ η₂ α e := by
    intro e
    have hcongr : ∑ x ∈ univ.filter (fun x : Fin 3329 => compressErrKEM 10 x.val = e),
        kemBFiber η₁ η₂ α (compressErrKEM 10 x.val) =
        ∑ _x ∈ univ.filter (fun x : Fin 3329 => compressErrKEM 10 x.val = e), kemBFiber η₁ η₂ α e :=
      Finset.sum_congr rfl (fun x hx => by simp only [mem_filter] at hx; rw [hx.2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hfib]
  have htot : (3329 : ℕ) = ∑ e ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
      (univ.filter (fun x : Fin 3329 => compressErrKEM 10 x.val = e)).card := by
    have := Finset.card_eq_sum_card_fiberwise hmaps
    simpa using this
  have hcm1 := compressErrKEM_10_card (-1) (Or.inl rfl)
  have hc0 := compressErrKEM_10_card 0 (Or.inr (Or.inl rfl))
  have hc1 := compressErrKEM_10_card 1 (Or.inr (Or.inr rfl))
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at htot ⊢
  rw [hcm1, hc0, hc1] at htot ⊢
  have hc2 : ((univ.filter (fun x : Fin 3329 => compressErrKEM 10 x.val = -2)).card : ℚ) +
      ((univ.filter (fun x : Fin 3329 => compressErrKEM 10 x.val = 2)).card : ℚ) = 257 := by
    exact_mod_cast (by omega :
      (univ.filter (fun x : Fin 3329 => compressErrKEM 10 x.val = -2)).card +
      (univ.filter (fun x : Fin 3329 => compressErrKEM 10 x.val = 2)).card = 257)
  rw [kemBFiber_neg η₁ η₂ α 2, kemBFiber_neg η₁ η₂ α 1]
  linear_combination kemBFiber η₁ η₂ α 2 * hc2

theorem ratMGF_kemB_d11 (η₁ η₂ : ℕ) (α : ℚ) (hα : α ≠ 0) :
    ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ 11) α =
      (1 / 3329 : ℚ) * (2048 * kemBFiber η₁ η₂ α 0 + 1281 * kemBFiber η₁ η₂ α 1) := by
  rw [ratMGF_kemB_fiber η₁ η₂ 11 α hα]
  apply congrArg ((1 / 3329 : ℚ) * ·)
  have hmaps : ∀ x ∈ (univ : Finset (Fin 3329)),
      compressErrKEM 11 x.val ∈ ({-1, 0, 1} : Finset ℤ) := by
    intro x _
    have hb := compressErrKEM_11_bound x
    rw [abs_le] at hb
    simp only [mem_insert, mem_singleton]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ e : ℤ, ∑ x ∈ univ.filter (fun x : Fin 3329 => compressErrKEM 11 x.val = e),
      kemBFiber η₁ η₂ α (compressErrKEM 11 x.val) =
      ((univ.filter (fun x : Fin 3329 => compressErrKEM 11 x.val = e)).card : ℚ) * kemBFiber η₁ η₂ α e := by
    intro e
    have hcongr : ∑ x ∈ univ.filter (fun x : Fin 3329 => compressErrKEM 11 x.val = e),
        kemBFiber η₁ η₂ α (compressErrKEM 11 x.val) =
        ∑ _x ∈ univ.filter (fun x : Fin 3329 => compressErrKEM 11 x.val = e), kemBFiber η₁ η₂ α e :=
      Finset.sum_congr rfl (fun x hx => by simp only [mem_filter] at hx; rw [hx.2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hfib]
  have htot : (3329 : ℕ) = ∑ e ∈ ({-1, 0, 1} : Finset ℤ),
      (univ.filter (fun x : Fin 3329 => compressErrKEM 11 x.val = e)).card := by
    have := Finset.card_eq_sum_card_fiberwise hmaps
    simpa using this
  have hc0 := compressErrKEM_11_card_0
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at htot ⊢
  rw [hc0] at htot ⊢
  have hc1 : ((univ.filter (fun x : Fin 3329 => compressErrKEM 11 x.val = -1)).card : ℚ) +
      ((univ.filter (fun x : Fin 3329 => compressErrKEM 11 x.val = 1)).card : ℚ) = 1281 := by
    exact_mod_cast (by omega :
      (univ.filter (fun x : Fin 3329 => compressErrKEM 11 x.val = -1)).card +
      (univ.filter (fun x : Fin 3329 => compressErrKEM 11 x.val = 1)).card = 1281)
  rw [kemBFiber_neg η₁ η₂ α 1]
  linear_combination kemBFiber η₁ η₂ α 1 * hc1

theorem geom_sum_Icc_bound (α : ℚ) (hα : 1 < α) (B : ℕ) :
    ∑ e ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α ^ e ≤ α ^ ((B : ℤ) + 1) / (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hαne : α ≠ 0 := ne_of_gt hα0
  have hsub_pos : 0 < α - 1 := by linarith
  have htel : (α - 1) * ∑ e ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α ^ e =
      α ^ ((B : ℤ) + 1) - α ^ (-(B : ℤ)) := by
    have hshift : ∑ e ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α ^ (e + 1) =
        ∑ e ∈ Finset.Icc (-(B : ℤ) + 1) ((B : ℤ) + 1), α ^ e := by
      refine Finset.sum_bij (fun e _ => e + 1) ?_ ?_ ?_ ?_
      · intro e he; simp only [mem_Icc] at he ⊢; omega
      · intro e₁ _ e₂ _ h; omega
      · intro e he; refine ⟨e - 1, ?_, by ring⟩; simp only [mem_Icc] at he ⊢; omega
      · intro e _; rfl
    have hmul : α * ∑ e ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α ^ e =
        ∑ e ∈ Finset.Icc (-(B : ℤ) + 1) ((B : ℤ) + 1), α ^ e := by
      rw [Finset.mul_sum, ← hshift]
      apply Finset.sum_congr rfl
      intro e _
      rw [zpow_add₀ hαne, zpow_one, mul_comm]
    have h1 : Finset.Icc (-(B : ℤ)) (B : ℤ) = insert (-(B : ℤ)) (Finset.Icc (-(B : ℤ) + 1) (B : ℤ)) := by
      ext e; simp only [mem_Icc, mem_insert]; omega
    have h2 : Finset.Icc (-(B : ℤ) + 1) ((B : ℤ) + 1) =
        insert ((B : ℤ) + 1) (Finset.Icc (-(B : ℤ) + 1) (B : ℤ)) := by
      ext e; simp only [mem_Icc, mem_insert]; omega
    have hn1 : -(B : ℤ) ∉ Finset.Icc (-(B : ℤ) + 1) (B : ℤ) := by simp
    have hn2 : (B : ℤ) + 1 ∉ Finset.Icc (-(B : ℤ) + 1) (B : ℤ) := by simp
    rw [sub_mul, one_mul, hmul]
    conv_lhs => rw [h2, h1, Finset.sum_insert hn2, Finset.sum_insert hn1]
    ring
  rw [le_div_iff₀ hsub_pos, mul_comm, htel]
  have hpos : 0 < α ^ (-(B : ℤ)) := zpow_pos hα0 _
  linarith

theorem ratMGF_kemC_two_sided_bound (η₂ d_v B : ℕ) (α : ℚ) (hα : 1 < α)
    (hB : ∀ x : Fin 3329, |compressErrKEM d_v x.val| ≤ B) :
    ratMGF (kemProbC η₂) (kemValC η₂ d_v) α +
      ratMGF (kemProbC η₂) (fun x => -kemValC η₂ d_v x) α ≤
      2 * (((α + 2 + α⁻¹) / 4) ^ η₂) * ((2 ^ d_v : ℚ) / 3329) *
        (α ^ ((B : ℤ) + 1) / (α - 1)) := by
  have hα0 : 0 < α := by linarith
  have hαne : α ≠ 0 := ne_of_gt hα0
  have hcv_bound : ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) →
      (1 / 3329 : ℚ) * ∑ x : Fin 3329, α ^ (sgn * compressErrKEM d_v x.val) ≤
        ((2 ^ d_v : ℚ) / 3329) * (α ^ ((B : ℤ) + 1) / (α - 1)) := by
    intro sgn hsgn
    have hmaps : ∀ x ∈ (univ : Finset (Fin 3329)),
        sgn * compressErrKEM d_v x.val ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
      intro x _
      have hb := hB x
      rw [abs_le] at hb
      simp only [mem_Icc]
      rcases hsgn with rfl | rfl <;> omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hsum_le : ∑ e ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        ∑ x ∈ univ.filter (fun x : Fin 3329 => sgn * compressErrKEM d_v x.val = e),
          α ^ (sgn * compressErrKEM d_v x.val) ≤
        (2 ^ d_v : ℚ) * (α ^ ((B : ℤ) + 1) / (α - 1)) := by
      calc ∑ e ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
            ∑ x ∈ univ.filter (fun x : Fin 3329 => sgn * compressErrKEM d_v x.val = e),
              α ^ (sgn * compressErrKEM d_v x.val)
          = ∑ e ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
              ((univ.filter (fun x : Fin 3329 => sgn * compressErrKEM d_v x.val = e)).card : ℚ) * α ^ e := by
            apply Finset.sum_congr rfl
            intro e _
            have hc : ∑ x ∈ univ.filter (fun x : Fin 3329 => sgn * compressErrKEM d_v x.val = e),
                α ^ (sgn * compressErrKEM d_v x.val) =
                ∑ _x ∈ univ.filter (fun x : Fin 3329 => sgn * compressErrKEM d_v x.val = e), α ^ e :=
              Finset.sum_congr rfl (fun x hx => by simp only [mem_filter] at hx; rw [hx.2])
            rw [hc, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (2 ^ d_v : ℚ) * α ^ e := by
            apply Finset.sum_le_sum
            intro e _
            have hcard : (univ.filter (fun x : Fin 3329 => sgn * compressErrKEM d_v x.val = e)).card ≤ 2 ^ d_v := by
              have heq : univ.filter (fun x : Fin 3329 => sgn * compressErrKEM d_v x.val = e) =
                  univ.filter (fun x : Fin 3329 => compressErrKEM d_v x.val = sgn * e) := by
                ext x; simp only [mem_filter, mem_univ, true_and]
                rcases hsgn with rfl | rfl <;> omega
              rw [heq]
              exact compressErrKEM_fibers_le d_v (sgn * e)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt (zpow_pos hα0 e))
        _ = (2 ^ d_v : ℚ) * ∑ e ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α ^ e := by rw [← Finset.mul_sum]
        _ ≤ (2 ^ d_v : ℚ) * (α ^ ((B : ℤ) + 1) / (α - 1)) :=
            mul_le_mul_of_nonneg_left (geom_sum_Icc_bound α hα B) (by positivity)
    calc (1 / 3329 : ℚ) * _ ≤ (1 / 3329 : ℚ) * ((2 ^ d_v : ℚ) * (α ^ ((B : ℤ) + 1) / (α - 1))) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = ((2 ^ d_v : ℚ) / 3329) * (α ^ ((B : ℤ) + 1) / (α - 1)) := by ring
  have hpos_eq : ratMGF (kemProbC η₂) (kemValC η₂ d_v) α =
      (((α + 2 + α⁻¹) / 4) ^ η₂) * ((1 / 3329 : ℚ) * ∑ x : Fin 3329, α ^ ((1 : ℤ) * compressErrKEM d_v x.val)) := by
    unfold ratMGF kemProbC kemValC
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ b : Fin (2 * η₂ + 1),
        ∑ x : Fin 3329, cbdProb η₂ b * (1 / 3329 : ℚ) * α ^ (((b.val : ℤ) - η₂) + compressErrKEM d_v x.val) =
        (cbdProb η₂ b * α ^ ((b.val : ℤ) - η₂)) * ((1 / 3329 : ℚ) * ∑ x : Fin 3329, α ^ ((1 : ℤ) * compressErrKEM d_v x.val)) := by
      intro b
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [zpow_add₀ hαne, one_mul]; ring
    simp_rw [hsplit, ← Finset.sum_mul, cbd_mgf_closed η₂ α hαne]
  have hneg_eq : ratMGF (kemProbC η₂) (fun x => -kemValC η₂ d_v x) α =
      (((α + 2 + α⁻¹) / 4) ^ η₂) * ((1 / 3329 : ℚ) * ∑ x : Fin 3329, α ^ ((-1 : ℤ) * compressErrKEM d_v x.val)) := by
    unfold ratMGF kemProbC kemValC
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ b : Fin (2 * η₂ + 1),
        ∑ x : Fin 3329, cbdProb η₂ b * (1 / 3329 : ℚ) * α ^ (-(((b.val : ℤ) - η₂) + compressErrKEM d_v x.val)) =
        (cbdProb η₂ b * (α⁻¹) ^ ((b.val : ℤ) - η₂)) * ((1 / 3329 : ℚ) * ∑ x : Fin 3329, α ^ ((-1 : ℤ) * compressErrKEM d_v x.val)) := by
      intro b
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have hexp : -(((b.val : ℤ) - η₂) + compressErrKEM d_v x.val) =
          -((b.val : ℤ) - η₂) + (-1 : ℤ) * compressErrKEM d_v x.val := by ring
      rw [hexp, zpow_add₀ hαne, inv_zpow, zpow_neg]; ring
    simp_rw [hsplit, ← Finset.sum_mul, cbd_mgf_closed η₂ α⁻¹ (inv_ne_zero hαne)]
    rw [inv_inv]
    congr 2; ring
  have hm_nn : 0 ≤ ((α + 2 + α⁻¹) / 4) ^ η₂ := by positivity
  rw [hpos_eq, hneg_eq]
  have h1 := mul_le_mul_of_nonneg_left (hcv_bound 1 (Or.inl rfl)) hm_nn
  have h2 := mul_le_mul_of_nonneg_left (hcv_bound (-1) (Or.inr rfl)) hm_nn
  linarith

/-! ### 5. Symbolic-Exponent Scientific-Notation Arithmetic Certificates (No Large-Power Expansion!) -/

theorem sci_sq_le (m₁ m₂ : ℚ) (e₁ e₂ : ℤ) (h : m₁ * m₁ ≤ m₂ * 10 ^ (e₂ - 2 * e₁)) :
    (m₁ * 10 ^ e₁) ^ 2 ≤ m₂ * 10 ^ e₂ := by
  have h10 : (10 : ℚ) ≠ 0 := by norm_num
  have hpos : 0 < (10 : ℚ) ^ (2 * e₁) := zpow_pos (by norm_num) _
  have heq : (m₁ * 10 ^ e₁) ^ 2 = (m₁ * m₁) * 10 ^ (2 * e₁) := by
    have hz : ((10 : ℚ) ^ e₁) ^ 2 = (10 : ℚ) ^ (2 * e₁) := by
      rw [sq, ← zpow_add₀ h10, two_mul]
    rw [mul_pow, hz, sq]
  have hrhs : m₂ * 10 ^ e₂ = (m₂ * 10 ^ (e₂ - 2 * e₁)) * 10 ^ (2 * e₁) := by
    rw [mul_assoc, ← zpow_add₀ h10]; congr 2; ring
  rw [heq, hrhs]
  exact mul_le_mul_of_nonneg_right h (le_of_lt hpos)

theorem sci_mul_le (m₁ m₂ m₃ : ℚ) (e₁ e₂ e₃ : ℤ) (h : m₁ * m₂ ≤ m₃ * 10 ^ (e₃ - e₁ - e₂)) :
    (m₁ * 10 ^ e₁) * (m₂ * 10 ^ e₂) ≤ m₃ * 10 ^ e₃ := by
  have h10 : (10 : ℚ) ≠ 0 := by norm_num
  have hpos : 0 < (10 : ℚ) ^ (e₁ + e₂) := zpow_pos (by norm_num) _
  have heq : (m₁ * 10 ^ e₁) * (m₂ * 10 ^ e₂) = (m₁ * m₂) * 10 ^ (e₁ + e₂) := by
    rw [zpow_add₀ h10]; ring
  have hrhs : m₃ * 10 ^ e₃ = (m₃ * 10 ^ (e₃ - e₁ - e₂)) * 10 ^ (e₁ + e₂) := by
    rw [mul_assoc, ← zpow_add₀ h10]; congr 2; ring
  rw [heq, hrhs]
  exact mul_le_mul_of_nonneg_right h (le_of_lt hpos)

theorem sci_le_sq (m₁ m₂ : ℚ) (e₁ e₂ : ℤ) (h : m₂ * 10 ^ (e₂ - 2 * e₁) ≤ m₁ * m₁) :
    m₂ * 10 ^ e₂ ≤ (m₁ * 10 ^ e₁) ^ 2 := by
  have h10 : (10 : ℚ) ≠ 0 := by norm_num
  have hpos : 0 < (10 : ℚ) ^ (2 * e₁) := zpow_pos (by norm_num) _
  have heq : (m₁ * 10 ^ e₁) ^ 2 = (m₁ * m₁) * 10 ^ (2 * e₁) := by
    have hz : ((10 : ℚ) ^ e₁) ^ 2 = (10 : ℚ) ^ (2 * e₁) := by
      rw [sq, ← zpow_add₀ h10, two_mul]
    rw [mul_pow, hz, sq]
  have hlhs : m₂ * 10 ^ e₂ = (m₂ * 10 ^ (e₂ - 2 * e₁)) * 10 ^ (2 * e₁) := by
    rw [mul_assoc, ← zpow_add₀ h10]; congr 2; ring
  rw [heq, hlhs]
  exact mul_le_mul_of_nonneg_right h (le_of_lt hpos)

theorem sci_le_mul (m₁ m₂ m₃ : ℚ) (e₁ e₂ e₃ : ℤ) (h : m₃ * 10 ^ (e₃ - e₁ - e₂) ≤ m₁ * m₂) :
    m₃ * 10 ^ e₃ ≤ (m₁ * 10 ^ e₁) * (m₂ * 10 ^ e₂) := by
  have h10 : (10 : ℚ) ≠ 0 := by norm_num
  have hpos : 0 < (10 : ℚ) ^ (e₁ + e₂) := zpow_pos (by norm_num) _
  have heq : (m₁ * 10 ^ e₁) * (m₂ * 10 ^ e₂) = (m₁ * m₂) * 10 ^ (e₁ + e₂) := by
    rw [zpow_add₀ h10]; ring
  have hlhs : m₃ * 10 ^ e₃ = (m₃ * 10 ^ (e₃ - e₁ - e₂)) * 10 ^ (e₁ + e₂) := by
    rw [mul_assoc, ← zpow_add₀ h10]; congr 2; ring
  rw [heq, hlhs]
  exact mul_le_mul_of_nonneg_right h (le_of_lt hpos)

theorem pow_step_ub {x b₁ b₂ : ℚ} (n m : ℕ) (hnm : m = 2 * n) (hx : 0 ≤ x)
    (h1 : x ^ n ≤ b₁) (h2 : b₁ ^ 2 ≤ b₂) : x ^ m ≤ b₂ := by
  subst hnm
  calc x ^ (2 * n) = (x ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    _ ≤ b₁ ^ 2 := pow_le_pow_left₀ (pow_nonneg hx n) h1 2
    _ ≤ b₂ := h2

theorem pow_step_lb {x b₁ b₂ : ℚ} (n m : ℕ) (hnm : m = 2 * n) (hb : 0 ≤ b₁)
    (h1 : b₁ ≤ x ^ n) (h2 : b₂ ≤ b₁ ^ 2) : b₂ ≤ x ^ m := by
  subst hnm
  calc b₂ ≤ b₁ ^ 2 := h2
    _ ≤ (x ^ n) ^ 2 := pow_le_pow_left₀ hb h1 2
    _ = x ^ (2 * n) := by rw [mul_comm, pow_mul]

-- Symbolic-variable power certificates (keep `a` / `x` abstract so `whnf` never expands huge powers!)

theorem sci_nonneg {m : ℚ} (e : ℤ) (hm : 0 ≤ m) : 0 ≤ m * (10 : ℚ) ^ e :=
  mul_nonneg hm (le_of_lt (zpow_pos (by norm_num) e))

theorem pow727_lb_32_25 (a : ℚ) (ha1 : (1280000 : ℚ) * 10 ^ (-6 : ℤ) ≤ a ^ 1) :
    (8742239 : ℚ) * 10 ^ (71 : ℤ) ≤ a ^ 727 := by
  have ha0 : 0 ≤ a := by
    have h1 : (0 : ℚ) ≤ (1280000 : ℚ) * 10 ^ (-6 : ℤ) := sci_nonneg _ (by norm_num)
    simpa using le_trans h1 ha1
  have ha2 : (1638400 : ℚ) * 10 ^ (-6 : ℤ) ≤ a ^ 2 := pow_step_lb 1 2 rfl (sci_nonneg _ (by norm_num)) ha1 (sci_le_sq _ _ _ _ (by norm_num))
  have ha4 : (2684354 : ℚ) * 10 ^ (-6 : ℤ) ≤ a ^ 4 := pow_step_lb 2 4 rfl (sci_nonneg _ (by norm_num)) ha2 (sci_le_sq _ _ _ _ (by norm_num))
  have ha8 : (7205756 : ℚ) * 10 ^ (-6 : ℤ) ≤ a ^ 8 := pow_step_lb 4 8 rfl (sci_nonneg _ (by norm_num)) ha4 (sci_le_sq _ _ _ _ (by norm_num))
  have ha16 : (5192291 : ℚ) * 10 ^ (-5 : ℤ) ≤ a ^ 16 := pow_step_lb 8 16 rfl (sci_nonneg _ (by norm_num)) ha8 (sci_le_sq _ _ _ _ (by norm_num))
  have ha32 : (2695988 : ℚ) * 10 ^ (-3 : ℤ) ≤ a ^ 32 := pow_step_lb 16 32 rfl (sci_nonneg _ (by norm_num)) ha16 (sci_le_sq _ _ _ _ (by norm_num))
  have ha64 : (7268351 : ℚ) * 10 ^ (0 : ℤ) ≤ a ^ 64 := pow_step_lb 32 64 rfl (sci_nonneg _ (by norm_num)) ha32 (sci_le_sq _ _ _ _ (by norm_num))
  have ha128 : (5282892 : ℚ) * 10 ^ (7 : ℤ) ≤ a ^ 128 := pow_step_lb 64 128 rfl (sci_nonneg _ (by norm_num)) ha64 (sci_le_sq _ _ _ _ (by norm_num))
  have ha256 : (2790894 : ℚ) * 10 ^ (21 : ℤ) ≤ a ^ 256 := pow_step_lb 128 256 rfl (sci_nonneg _ (by norm_num)) ha128 (sci_le_sq _ _ _ _ (by norm_num))
  have ha512 : (7789089 : ℚ) * 10 ^ (48 : ℤ) ≤ a ^ 512 := pow_step_lb 256 512 rfl (sci_nonneg _ (by norm_num)) ha256 (sci_le_sq _ _ _ _ (by norm_num))
  have hp3 : (2097152 : ℚ) * 10 ^ (-6 : ℤ) ≤ a ^ 1 * a ^ 2 :=
    le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul ha1 ha2 (sci_nonneg _ (by norm_num)) (pow_nonneg ha0 _))
  have hp7 : (5629498 : ℚ) * 10 ^ (-6 : ℤ) ≤ (a ^ 1 * a ^ 2) * a ^ 4 :=
    le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp3 ha4 (sci_nonneg _ (by norm_num)) (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg ha0 _)))
  have hp23 : (2922999 : ℚ) * 10 ^ (-4 : ℤ) ≤ ((a ^ 1 * a ^ 2) * a ^ 4) * a ^ 16 :=
    le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp7 ha16 (sci_nonneg _ (by norm_num)) (le_trans (sci_nonneg _ (by norm_num)) hp7))
  have hp87 : (2124538 : ℚ) * 10 ^ (3 : ℤ) ≤ (((a ^ 1 * a ^ 2) * a ^ 4) * a ^ 16) * a ^ 64 :=
    le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp23 ha64 (sci_nonneg _ (by norm_num)) (le_trans (sci_nonneg _ (by norm_num)) hp23))
  have hp215 : (1122370 : ℚ) * 10 ^ (17 : ℤ) ≤ ((((a ^ 1 * a ^ 2) * a ^ 4) * a ^ 16) * a ^ 64) * a ^ 128 :=
    le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp87 ha128 (sci_nonneg _ (by norm_num)) (le_trans (sci_nonneg _ (by norm_num)) hp87))
  have hpow : (((((a ^ 1 * a ^ 2) * a ^ 4) * a ^ 16) * a ^ 64) * a ^ 128) * a ^ 512 = a ^ 727 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  rw [← hpow]
  exact le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp215 ha512 (sci_nonneg _ (by norm_num)) (le_trans (sci_nonneg _ (by norm_num)) hp215))

theorem pow_lb_27_20 (a : ℚ) (ha1 : (1350000 : ℚ) * 10 ^ (-6 : ℤ) ≤ a ^ 1) :
    (5657454 : ℚ) * 10 ^ (88 : ℤ) ≤ a ^ 727 ∧ (3388247 : ℚ) * 10 ^ (95 : ℤ) ≤ a ^ 779 := by
  have ha0 : 0 ≤ a := by
    have h1 : (0 : ℚ) ≤ (1350000 : ℚ) * 10 ^ (-6 : ℤ) := sci_nonneg _ (by norm_num)
    simpa using le_trans h1 ha1
  have ha2 : (1822500 : ℚ) * 10 ^ (-6 : ℤ) ≤ a ^ 2 := pow_step_lb 1 2 rfl (sci_nonneg _ (by norm_num)) ha1 (sci_le_sq _ _ _ _ (by norm_num))
  have ha4 : (3321506 : ℚ) * 10 ^ (-6 : ℤ) ≤ a ^ 4 := pow_step_lb 2 4 rfl (sci_nonneg _ (by norm_num)) ha2 (sci_le_sq _ _ _ _ (by norm_num))
  have ha8 : (1103240 : ℚ) * 10 ^ (-5 : ℤ) ≤ a ^ 8 := pow_step_lb 4 8 rfl (sci_nonneg _ (by norm_num)) ha4 (sci_le_sq _ _ _ _ (by norm_num))
  have ha16 : (1217138 : ℚ) * 10 ^ (-4 : ℤ) ≤ a ^ 16 := pow_step_lb 8 16 rfl (sci_nonneg _ (by norm_num)) ha8 (sci_le_sq _ _ _ _ (by norm_num))
  have ha32 : (1481424 : ℚ) * 10 ^ (-2 : ℤ) ≤ a ^ 32 := pow_step_lb 16 32 rfl (sci_nonneg _ (by norm_num)) ha16 (sci_le_sq _ _ _ _ (by norm_num))
  have ha64 : (2194617 : ℚ) * 10 ^ (2 : ℤ) ≤ a ^ 64 := pow_step_lb 32 64 rfl (sci_nonneg _ (by norm_num)) ha32 (sci_le_sq _ _ _ _ (by norm_num))
  have ha128 : (4816343 : ℚ) * 10 ^ (10 : ℤ) ≤ a ^ 128 := pow_step_lb 64 128 rfl (sci_nonneg _ (by norm_num)) ha64 (sci_le_sq _ _ _ _ (by norm_num))
  have ha256 : (2319715 : ℚ) * 10 ^ (27 : ℤ) ≤ a ^ 256 := pow_step_lb 128 256 rfl (sci_nonneg _ (by norm_num)) ha128 (sci_le_sq _ _ _ _ (by norm_num))
  have ha512 : (5381077 : ℚ) * 10 ^ (60 : ℤ) ≤ a ^ 512 := pow_step_lb 256 512 rfl (sci_nonneg _ (by norm_num)) ha256 (sci_le_sq _ _ _ _ (by norm_num))
  have hp3 : (2460375 : ℚ) * 10 ^ (-6 : ℤ) ≤ a ^ 1 * a ^ 2 :=
    le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul ha1 ha2 (sci_nonneg _ (by norm_num)) (pow_nonneg ha0 _))
  constructor
  · have hp7 : (8172150 : ℚ) * 10 ^ (-6 : ℤ) ≤ (a ^ 1 * a ^ 2) * a ^ 4 :=
      le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp3 ha4 (sci_nonneg _ (by norm_num)) (le_trans (sci_nonneg _ (by norm_num)) hp3))
    have hp23 : (9946634 : ℚ) * 10 ^ (-4 : ℤ) ≤ ((a ^ 1 * a ^ 2) * a ^ 4) * a ^ 16 :=
      le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp7 ha16 (sci_nonneg _ (by norm_num)) (le_trans (sci_nonneg _ (by norm_num)) hp7))
    have hp87 : (2182905 : ℚ) * 10 ^ (5 : ℤ) ≤ (((a ^ 1 * a ^ 2) * a ^ 4) * a ^ 16) * a ^ 64 :=
      le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp23 ha64 (sci_nonneg _ (by norm_num)) (le_trans (sci_nonneg _ (by norm_num)) hp23))
    have hp215 : (1051361 : ℚ) * 10 ^ (22 : ℤ) ≤ ((((a ^ 1 * a ^ 2) * a ^ 4) * a ^ 16) * a ^ 64) * a ^ 128 :=
      le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp87 ha128 (sci_nonneg _ (by norm_num)) (le_trans (sci_nonneg _ (by norm_num)) hp87))
    have hpow : (((((a ^ 1 * a ^ 2) * a ^ 4) * a ^ 16) * a ^ 64) * a ^ 128) * a ^ 512 = a ^ 727 := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    rw [← hpow]
    exact le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp215 ha512 (sci_nonneg _ (by norm_num)) (le_trans (sci_nonneg _ (by norm_num)) hp215))
  · have hp11 : (2714384 : ℚ) * 10 ^ (-5 : ℤ) ≤ (a ^ 1 * a ^ 2) * a ^ 8 :=
      le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp3 ha8 (sci_nonneg _ (by norm_num)) (le_trans (sci_nonneg _ (by norm_num)) hp3))
    have hp267 : (6296597 : ℚ) * 10 ^ (28 : ℤ) ≤ ((a ^ 1 * a ^ 2) * a ^ 8) * a ^ 256 :=
      le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp11 ha256 (sci_nonneg _ (by norm_num)) (le_trans (sci_nonneg _ (by norm_num)) hp11))
    have hpow : (((a ^ 1 * a ^ 2) * a ^ 8) * a ^ 256) * a ^ 512 = a ^ 779 := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    rw [← hpow]
    exact le_trans (sci_le_mul _ _ _ _ _ _ (by norm_num)) (mul_le_mul hp267 ha512 (sci_nonneg _ (by norm_num)) (le_trans (sci_nonneg _ (by norm_num)) hp267))

theorem pow512_ub_512 (x : ℚ) (hx_nn : 0 ≤ x) (hx1 : x ^ 1 ≤ (1179891 : ℚ) * 10 ^ (-6 : ℤ)) :
    x ^ 512 ≤ (6068803 : ℚ) * 10 ^ (30 : ℤ) := by
  have hx2 : x ^ 2 ≤ (1392143 : ℚ) * 10 ^ (-6 : ℤ) := pow_step_ub 1 2 rfl hx_nn hx1 (sci_sq_le _ _ _ _ (by norm_num))
  have hx4 : x ^ 4 ≤ (1938063 : ℚ) * 10 ^ (-6 : ℤ) := pow_step_ub 2 4 rfl hx_nn hx2 (sci_sq_le _ _ _ _ (by norm_num))
  have hx8 : x ^ 8 ≤ (3756089 : ℚ) * 10 ^ (-6 : ℤ) := pow_step_ub 4 8 rfl hx_nn hx4 (sci_sq_le _ _ _ _ (by norm_num))
  have hx16 : x ^ 16 ≤ (1410821 : ℚ) * 10 ^ (-5 : ℤ) := pow_step_ub 8 16 rfl hx_nn hx8 (sci_sq_le _ _ _ _ (by norm_num))
  have hx32 : x ^ 32 ≤ (1990416 : ℚ) * 10 ^ (-4 : ℤ) := pow_step_ub 16 32 rfl hx_nn hx16 (sci_sq_le _ _ _ _ (by norm_num))
  have hx64 : x ^ 64 ≤ (3961756 : ℚ) * 10 ^ (-2 : ℤ) := pow_step_ub 32 64 rfl hx_nn hx32 (sci_sq_le _ _ _ _ (by norm_num))
  have hx128 : x ^ 128 ≤ (1569552 : ℚ) * 10 ^ (3 : ℤ) := pow_step_ub 64 128 rfl hx_nn hx64 (sci_sq_le _ _ _ _ (by norm_num))
  have hx256 : x ^ 256 ≤ (2463494 : ℚ) * 10 ^ (12 : ℤ) := pow_step_ub 128 256 rfl hx_nn hx128 (sci_sq_le _ _ _ _ (by norm_num))
  exact pow_step_ub 256 512 rfl hx_nn hx256 (sci_sq_le _ _ _ _ (by norm_num))

theorem pow768_ub_768 (x : ℚ) (hx_nn : 0 ≤ x) (hx1 : x ^ 1 ≤ (1147440 : ℚ) * 10 ^ (-6 : ℤ)) :
    x ^ 768 ≤ (7459535 : ℚ) * 10 ^ (39 : ℤ) := by
  have hx2 : x ^ 2 ≤ (1316619 : ℚ) * 10 ^ (-6 : ℤ) := pow_step_ub 1 2 rfl hx_nn hx1 (sci_sq_le _ _ _ _ (by norm_num))
  have hx4 : x ^ 4 ≤ (1733486 : ℚ) * 10 ^ (-6 : ℤ) := pow_step_ub 2 4 rfl hx_nn hx2 (sci_sq_le _ _ _ _ (by norm_num))
  have hx8 : x ^ 8 ≤ (3004974 : ℚ) * 10 ^ (-6 : ℤ) := pow_step_ub 4 8 rfl hx_nn hx4 (sci_sq_le _ _ _ _ (by norm_num))
  have hx16 : x ^ 16 ≤ (9029869 : ℚ) * 10 ^ (-6 : ℤ) := pow_step_ub 8 16 rfl hx_nn hx8 (sci_sq_le _ _ _ _ (by norm_num))
  have hx32 : x ^ 32 ≤ (8153854 : ℚ) * 10 ^ (-5 : ℤ) := pow_step_ub 16 32 rfl hx_nn hx16 (sci_sq_le _ _ _ _ (by norm_num))
  have hx64 : x ^ 64 ≤ (6648534 : ℚ) * 10 ^ (-3 : ℤ) := pow_step_ub 32 64 rfl hx_nn hx32 (sci_sq_le _ _ _ _ (by norm_num))
  have hx128 : x ^ 128 ≤ (4420301 : ℚ) * 10 ^ (1 : ℤ) := pow_step_ub 64 128 rfl hx_nn hx64 (sci_sq_le _ _ _ _ (by norm_num))
  have hx256 : x ^ 256 ≤ (1953907 : ℚ) * 10 ^ (9 : ℤ) := pow_step_ub 128 256 rfl hx_nn hx128 (sci_sq_le _ _ _ _ (by norm_num))
  have hx512 : x ^ 512 ≤ (3817753 : ℚ) * 10 ^ (24 : ℤ) := pow_step_ub 256 512 rfl hx_nn hx256 (sci_sq_le _ _ _ _ (by norm_num))
  have hpow : x ^ 768 = x ^ 512 * x ^ 256 := by rw [← pow_add]
  rw [hpow]
  exact le_trans (mul_le_mul hx512 hx256 (pow_nonneg hx_nn _) (sci_nonneg _ (by norm_num))) (sci_mul_le _ _ _ _ _ _ (by norm_num))

theorem pow1024_ub_1024 (x : ℚ) (hx_nn : 0 ≤ x) (hx1 : x ^ 1 ≤ (1117394 : ℚ) * 10 ^ (-6 : ℤ)) :
    x ^ 1024 ≤ (2309356 : ℚ) * 10 ^ (43 : ℤ) := by
  have hx2 : x ^ 2 ≤ (1248570 : ℚ) * 10 ^ (-6 : ℤ) := pow_step_ub 1 2 rfl hx_nn hx1 (sci_sq_le _ _ _ _ (by norm_num))
  have hx4 : x ^ 4 ≤ (1558928 : ℚ) * 10 ^ (-6 : ℤ) := pow_step_ub 2 4 rfl hx_nn hx2 (sci_sq_le _ _ _ _ (by norm_num))
  have hx8 : x ^ 8 ≤ (2430257 : ℚ) * 10 ^ (-6 : ℤ) := pow_step_ub 4 8 rfl hx_nn hx4 (sci_sq_le _ _ _ _ (by norm_num))
  have hx16 : x ^ 16 ≤ (5906150 : ℚ) * 10 ^ (-6 : ℤ) := pow_step_ub 8 16 rfl hx_nn hx8 (sci_sq_le _ _ _ _ (by norm_num))
  have hx32 : x ^ 32 ≤ (3488261 : ℚ) * 10 ^ (-5 : ℤ) := pow_step_ub 16 32 rfl hx_nn hx16 (sci_sq_le _ _ _ _ (by norm_num))
  have hx64 : x ^ 64 ≤ (1216797 : ℚ) * 10 ^ (-3 : ℤ) := pow_step_ub 32 64 rfl hx_nn hx32 (sci_sq_le _ _ _ _ (by norm_num))
  have hx128 : x ^ 128 ≤ (1480595 : ℚ) * 10 ^ (0 : ℤ) := pow_step_ub 64 128 rfl hx_nn hx64 (sci_sq_le _ _ _ _ (by norm_num))
  have hx256 : x ^ 256 ≤ (2192162 : ℚ) * 10 ^ (6 : ℤ) := pow_step_ub 128 256 rfl hx_nn hx128 (sci_sq_le _ _ _ _ (by norm_num))
  have hx512 : x ^ 512 ≤ (4805575 : ℚ) * 10 ^ (18 : ℤ) := pow_step_ub 256 512 rfl hx_nn hx256 (sci_sq_le _ _ _ _ (by norm_num))
  exact pow_step_ub 512 1024 rfl hx_nn hx512 (sci_sq_le _ _ _ _ (by norm_num))

/-! ### 6. Certified Pure-`ℚ` DFP Bounds for ML-KEM-512, ML-KEM-768, and ML-KEM-1024 -/

theorem mlkem_dfp_reduction (k η₁ η₂ d_u d_v Bv target : ℕ) (α : ℚ) (hα : 1 < α)
    (hBv : ∀ x : Fin 3329, |compressErrKEM d_v x.val| ≤ Bv)
    (hBv_le : Bv + 1 ≤ 832)
    (hmain : (512 * (2 ^ d_v : ℚ) / 3329) * (((α + 2 + α⁻¹) / 4) ^ η₂ / (α - 1)) *
        (2 : ℚ) ^ target *
        (ratMGF (kemProbA η₁) (kemValA η₁) α * ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k) <
        α ^ (832 - (Bv + 1))) :
    256 * mlkemCoeffFailProb k η₁ η₂ d_u d_v 832 < (2 : ℚ) ^ (-(target : ℤ)) := by
  have hα0 : 0 < α := by linarith
  have hαne : α ≠ 0 := ne_of_gt hα0
  have hA_nn : 0 ≤ ratMGF (kemProbA η₁) (kemValA η₁) α :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (kemProbA_nonneg η₁ x) (le_of_lt (zpow_pos hα0 _)))
  have hB_nn : 0 ≤ ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (kemProbB_nonneg η₁ η₂ x) (le_of_lt (zpow_pos hα0 _)))
  have hch := mlkem_single_coeff_chernoff k η₁ η₂ d_u d_v 832 α hα
  have hC := ratMGF_kemC_two_sided_bound η₂ d_v Bv α hα hBv
  have hAB_nn : 0 ≤ (ratMGF (kemProbA η₁) (kemValA η₁) α) ^ (256 * k) *
      (ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k) :=
    mul_nonneg (pow_nonneg hA_nn _) (pow_nonneg hB_nn _)
  have hcomb : 256 * mlkemCoeffFailProb k η₁ η₂ d_u d_v 832 ≤
      α ^ (-(832 : ℤ)) * α ^ ((Bv : ℤ) + 1) *
        ((512 * (2 ^ d_v : ℚ) / 3329) * (((α + 2 + α⁻¹) / 4) ^ η₂ / (α - 1)) *
        (ratMGF (kemProbA η₁) (kemValA η₁) α * ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k)) := by
    have h1 := mul_le_mul_of_nonneg_left hch (by norm_num : (0 : ℚ) ≤ 256)
    have h2 := mul_le_mul_of_nonneg_left hC hAB_nn
    have h3 := mul_le_mul_of_nonneg_left h2
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 256) (le_of_lt (zpow_pos hα0 (-(832 : ℤ)))))
    calc 256 * mlkemCoeffFailProb k η₁ η₂ d_u d_v 832
        ≤ 256 * (α ^ (-(832 : ℤ)) * ((ratMGF (kemProbA η₁) (kemValA η₁) α) ^ (256 * k) *
            (ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k) *
            (ratMGF (kemProbC η₂) (kemValC η₂ d_v) α +
              ratMGF (kemProbC η₂) (fun x => -kemValC η₂ d_v x) α))) := h1
      _ ≤ 256 * α ^ (-(832 : ℤ)) * ((ratMGF (kemProbA η₁) (kemValA η₁) α) ^ (256 * k) *
            (ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k) *
            (2 * (((α + 2 + α⁻¹) / 4) ^ η₂) * ((2 ^ d_v : ℚ) / 3329) *
              (α ^ ((Bv : ℤ) + 1) / (α - 1)))) := by
          linarith
      _ = _ := by rw [mul_pow]; ring
  have hexp : α ^ (-(832 : ℤ)) * α ^ ((Bv : ℤ) + 1) = (α ^ (832 - (Bv + 1)))⁻¹ := by
    rw [← zpow_add₀ hαne, ← zpow_natCast, ← zpow_neg]
    apply congrArg (α ^ ·)
    omega
  rw [hexp] at hcomb
  have hpos_a : 0 < α ^ (832 - (Bv + 1)) := pow_pos hα0 _
  have hpos_2 : 0 < (2 : ℚ) ^ target := by positivity
  have hstrict : (α ^ (832 - (Bv + 1)))⁻¹ *
      ((512 * (2 ^ d_v : ℚ) / 3329) * (((α + 2 + α⁻¹) / 4) ^ η₂ / (α - 1)) *
      (ratMGF (kemProbA η₁) (kemValA η₁) α * ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k)) <
      (2 : ℚ) ^ (-(target : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_mul_lt_iff₀ hpos_a, lt_mul_inv_iff₀ hpos_2]
    linarith
  exact lt_of_le_of_lt hcomb hstrict

theorem choose_6_2 : Nat.choose 6 2 = 15 := rfl
theorem choose_6_3 : Nat.choose 6 3 = 20 := rfl
theorem choose_6_4 : Nat.choose 6 4 = 15 := rfl
theorem choose_4_2 : Nat.choose 4 2 = 6 := rfl

theorem mlkem512_certified :
    256 * mlkemCoeffFailProb 2 3 2 10 4 832 < (2 : ℚ) ^ (-133 : ℤ) := by
  apply mlkem_dfp_reduction 2 3 2 10 4 104 133 (32 / 25 : ℚ) (by norm_num) compressErrKEM_4_bound (by omega)
  have hA : ratMGF (kemProbA 3) (kemValA 3) (32 / 25 : ℚ) ≤ (1074542 : ℚ) * 10 ^ (-6 : ℤ) := by
    rw [ratMGF_kemA_closed 3 (32 / 25) (by norm_num)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, cbdProb]
    norm_num [choose_6_2, choose_6_3, choose_6_4]
  have hB : ratMGF (kemProbB 3 2) (kemValB 3 2 10) (32 / 25 : ℚ) ≤ (1098040 : ℚ) * 10 ^ (-6 : ℤ) := by
    rw [ratMGF_kemB_d10 3 2 (32 / 25) (by norm_num)]
    unfold kemBFiber
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, cbdProb]
    norm_num [choose_6_2, choose_6_3, choose_6_4]
  have hA_nn : 0 ≤ ratMGF (kemProbA 3) (kemValA 3) (32 / 25 : ℚ) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (kemProbA_nonneg 3 x) (le_of_lt (zpow_pos (by norm_num) _)))
  have hB_nn : 0 ≤ ratMGF (kemProbB 3 2) (kemValB 3 2 10) (32 / 25 : ℚ) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (kemProbB_nonneg 3 2 x) (le_of_lt (zpow_pos (by norm_num) _)))
  set x := ratMGF (kemProbA 3) (kemValA 3) (32 / 25 : ℚ) * ratMGF (kemProbB 3 2) (kemValB 3 2 10) (32 / 25 : ℚ)
  have hx_nn : 0 ≤ x := mul_nonneg hA_nn hB_nn
  have hx1 : x ^ 1 ≤ (1179891 : ℚ) * 10 ^ (-6 : ℤ) := by
    rw [pow_one]
    exact le_trans (mul_le_mul hA hB hB_nn (by positivity)) (sci_mul_le _ _ _ _ _ _ (by norm_num))
  have hx512 : x ^ (256 * 2) ≤ (6068803 : ℚ) * 10 ^ (30 : ℤ) := pow512_ub_512 x hx_nn hx1
  have hC : (512 * (2 ^ 4 : ℚ) / 3329) * ((((32 / 25 : ℚ) + 2 + (32 / 25 : ℚ)⁻¹) / 4) ^ 2 / (32 / 25 - 1)) ≤
      (905978 : ℚ) * 10 ^ (-5 : ℤ) := by norm_num
  have h2pow : (2 : ℚ) ^ 133 ≤ (1088904 : ℚ) * 10 ^ (34 : ℤ) := by norm_num
  have hlhs : (512 * (2 ^ 4 : ℚ) / 3329) * ((((32 / 25 : ℚ) + 2 + (32 / 25 : ℚ)⁻¹) / 4) ^ 2 / (32 / 25 - 1)) *
      (2 : ℚ) ^ 133 * x ^ (256 * 2) ≤ (5987020 : ℚ) * 10 ^ (71 : ℤ) := by
    have h1 : _ * (2 : ℚ) ^ 133 ≤ (9865240 : ℚ) * 10 ^ (34 : ℤ) :=
      le_trans (mul_le_mul hC h2pow (by positivity) (sci_nonneg _ (by norm_num))) (sci_mul_le _ _ _ _ _ _ (by norm_num))
    exact le_trans (mul_le_mul h1 hx512 (pow_nonneg hx_nn _) (sci_nonneg _ (by norm_num))) (sci_mul_le _ _ _ _ _ _ (by norm_num))
  have hp727 : (8742239 : ℚ) * 10 ^ (71 : ℤ) ≤ (32 / 25 : ℚ) ^ (832 - (104 + 1)) :=
    pow727_lb_32_25 (32 / 25) (by norm_num)
  have hlt : (5987020 : ℚ) * 10 ^ (71 : ℤ) < (8742239 : ℚ) * 10 ^ (71 : ℤ) :=
    mul_lt_mul_of_pos_right (by norm_num) (zpow_pos (by norm_num) _)
  exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hlt hp727)

theorem ratMGF_kemA_2_ub :
    ratMGF (kemProbA 2) (kemValA 2) (27 / 20 : ℚ) ≤ (1047219 : ℚ) * 10 ^ (-6 : ℤ) := by
  rw [ratMGF_kemA_closed 2 (27 / 20) (by norm_num)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, cbdProb]
  norm_num [choose_4_2]

theorem mlkem768_certified :
    256 * mlkemCoeffFailProb 3 2 2 10 4 832 < (2 : ℚ) ^ (-159 : ℤ) := by
  apply mlkem_dfp_reduction 3 2 2 10 4 104 159 (27 / 20 : ℚ) (by norm_num) compressErrKEM_4_bound (by omega)
  have hA := ratMGF_kemA_2_ub
  have hB : ratMGF (kemProbB 2 2) (kemValB 2 2 10) (27 / 20 : ℚ) ≤ (1095702 : ℚ) * 10 ^ (-6 : ℤ) := by
    rw [ratMGF_kemB_d10 2 2 (27 / 20) (by norm_num)]
    unfold kemBFiber
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, cbdProb]
    norm_num [choose_4_2]
  have hA_nn : 0 ≤ ratMGF (kemProbA 2) (kemValA 2) (27 / 20 : ℚ) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (kemProbA_nonneg 2 x) (le_of_lt (zpow_pos (by norm_num) _)))
  have hB_nn : 0 ≤ ratMGF (kemProbB 2 2) (kemValB 2 2 10) (27 / 20 : ℚ) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (kemProbB_nonneg 2 2 x) (le_of_lt (zpow_pos (by norm_num) _)))
  set x := ratMGF (kemProbA 2) (kemValA 2) (27 / 20 : ℚ) * ratMGF (kemProbB 2 2) (kemValB 2 2 10) (27 / 20 : ℚ)
  have hx_nn : 0 ≤ x := mul_nonneg hA_nn hB_nn
  have hx1 : x ^ 1 ≤ (1147440 : ℚ) * 10 ^ (-6 : ℤ) := by
    rw [pow_one]
    exact le_trans (mul_le_mul hA hB hB_nn (by positivity)) (sci_mul_le _ _ _ _ _ _ (by norm_num))
  have hx768 : x ^ (256 * 3) ≤ (7459535 : ℚ) * 10 ^ (39 : ℤ) := pow768_ub_768 x hx_nn hx1
  have hC : (512 * (2 ^ 4 : ℚ) / 3329) * ((((27 / 20 : ℚ) + 2 + (27 / 20 : ℚ)⁻¹) / 4) ^ 2 / (27 / 20 - 1)) ≤
      (735347 : ℚ) * 10 ^ (-5 : ℤ) := by norm_num
  have h2pow : (2 : ℚ) ^ 159 ≤ (7307509 : ℚ) * 10 ^ (41 : ℤ) := by norm_num
  have hlhs : (512 * (2 ^ 4 : ℚ) / 3329) * ((((27 / 20 : ℚ) + 2 + (27 / 20 : ℚ)⁻¹) / 4) ^ 2 / (27 / 20 - 1)) *
      (2 : ℚ) ^ 159 * x ^ (256 * 3) ≤ (4008425 : ℚ) * 10 ^ (88 : ℤ) := by
    have h1 : _ * (2 : ℚ) ^ 159 ≤ (5373556 : ℚ) * 10 ^ (42 : ℤ) :=
      le_trans (mul_le_mul hC h2pow (by positivity) (sci_nonneg _ (by norm_num))) (sci_mul_le _ _ _ _ _ _ (by norm_num))
    exact le_trans (mul_le_mul h1 hx768 (pow_nonneg hx_nn _) (sci_nonneg _ (by norm_num))) (sci_mul_le _ _ _ _ _ _ (by norm_num))
  have hp727 : (5657454 : ℚ) * 10 ^ (88 : ℤ) ≤ (27 / 20 : ℚ) ^ (832 - (104 + 1)) :=
    (pow_lb_27_20 (27 / 20) (by norm_num)).1
  have hlt : (4008425 : ℚ) * 10 ^ (88 : ℤ) < (5657454 : ℚ) * 10 ^ (88 : ℤ) :=
    mul_lt_mul_of_pos_right (by norm_num) (zpow_pos (by norm_num) _)
  exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hlt hp727)

theorem mlkem1024_certified :
    256 * mlkemCoeffFailProb 4 2 2 11 5 832 < (2 : ℚ) ^ (-169 : ℤ) := by
  apply mlkem_dfp_reduction 4 2 2 11 5 52 169 (27 / 20 : ℚ) (by norm_num) compressErrKEM_5_bound (by omega)
  have hA := ratMGF_kemA_2_ub
  have hB : ratMGF (kemProbB 2 2) (kemValB 2 2 11) (27 / 20 : ℚ) ≤ (1067010 : ℚ) * 10 ^ (-6 : ℤ) := by
    rw [ratMGF_kemB_d11 2 2 (27 / 20) (by norm_num)]
    unfold kemBFiber
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, cbdProb]
    norm_num [choose_4_2]
  have hA_nn : 0 ≤ ratMGF (kemProbA 2) (kemValA 2) (27 / 20 : ℚ) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (kemProbA_nonneg 2 x) (le_of_lt (zpow_pos (by norm_num) _)))
  have hB_nn : 0 ≤ ratMGF (kemProbB 2 2) (kemValB 2 2 11) (27 / 20 : ℚ) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (kemProbB_nonneg 2 2 x) (le_of_lt (zpow_pos (by norm_num) _)))
  set x := ratMGF (kemProbA 2) (kemValA 2) (27 / 20 : ℚ) * ratMGF (kemProbB 2 2) (kemValB 2 2 11) (27 / 20 : ℚ)
  have hx_nn : 0 ≤ x := mul_nonneg hA_nn hB_nn
  have hx1 : x ^ 1 ≤ (1117394 : ℚ) * 10 ^ (-6 : ℤ) := by
    rw [pow_one]
    exact le_trans (mul_le_mul hA hB hB_nn (by positivity)) (sci_mul_le _ _ _ _ _ _ (by norm_num))
  have hx1024 : x ^ (256 * 4) ≤ (2309356 : ℚ) * 10 ^ (43 : ℤ) := pow1024_ub_1024 x hx_nn hx1
  have hC : (512 * (2 ^ 5 : ℚ) / 3329) * ((((27 / 20 : ℚ) + 2 + (27 / 20 : ℚ)⁻¹) / 4) ^ 2 / (27 / 20 - 1)) ≤
      (147070 : ℚ) * 10 ^ (-4 : ℤ) := by norm_num
  have h2pow : (2 : ℚ) ^ 169 ≤ (7482889 : ℚ) * 10 ^ (44 : ℤ) := by norm_num
  have hlhs : (512 * (2 ^ 5 : ℚ) / 3329) * ((((27 / 20 : ℚ) + 2 + (27 / 20 : ℚ)⁻¹) / 4) ^ 2 / (27 / 20 - 1)) *
      (2 : ℚ) ^ 169 * x ^ (256 * 4) ≤ (2541468 : ℚ) * 10 ^ (95 : ℤ) := by
    have h1 : _ * (2 : ℚ) ^ 169 ≤ (1100509 : ℚ) * 10 ^ (46 : ℤ) :=
      le_trans (mul_le_mul hC h2pow (by positivity) (sci_nonneg _ (by norm_num))) (sci_mul_le _ _ _ _ _ _ (by norm_num))
    exact le_trans (mul_le_mul h1 hx1024 (pow_nonneg hx_nn _) (sci_nonneg _ (by norm_num))) (sci_mul_le _ _ _ _ _ _ (by norm_num))
  have hp779 : (3388247 : ℚ) * 10 ^ (95 : ℤ) ≤ (27 / 20 : ℚ) ^ (832 - (52 + 1)) :=
    (pow_lb_27_20 (27 / 20) (by norm_num)).2
  have hlt : (2541468 : ℚ) * 10 ^ (95 : ℤ) < (3388247 : ℚ) * 10 ^ (95 : ℤ) :=
    mul_lt_mul_of_pos_right (by norm_num) (zpow_pos (by norm_num) _)
  exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hlt hp779)

public theorem mlkem_512_768_1024_certified_dfp_bounds_proof :
    (∀ η : ℕ, (∀ k, 0 ≤ cbdProb η k) ∧ ∑ k : Fin (2 * η + 1), cbdProb η k = 1) ∧
    (∀ (k η₁ η₂ d_u d_v T : ℕ) (α : ℚ), 1 < α →
      mlkemCoeffFailProb k η₁ η₂ d_u d_v T ≤
        α ^ (-(T : ℤ)) *
          ((ratMGF (kemProbA η₁) (kemValA η₁) α) ^ (256 * k) *
            (ratMGF (kemProbB η₁ η₂) (kemValB η₁ η₂ d_u) α) ^ (256 * k) *
            (ratMGF (kemProbC η₂) (kemValC η₂ d_v) α +
              ratMGF (kemProbC η₂) (fun x => -kemValC η₂ d_v x) α))) ∧
    256 * mlkemCoeffFailProb 2 3 2 10 4 832 < (2 : ℚ) ^ (-133 : ℤ) ∧
    256 * mlkemCoeffFailProb 3 2 2 10 4 832 < (2 : ℚ) ^ (-159 : ℤ) ∧
    256 * mlkemCoeffFailProb 4 2 2 11 5 832 < (2 : ℚ) ^ (-169 : ℤ) :=
  ⟨fun η => ⟨cbdProb_nonneg η, cbdProb_sum_eq_one η⟩, mlkem_single_coeff_chernoff,
    mlkem512_certified, mlkem768_certified, mlkem1024_certified⟩

end NistPQCBounds
