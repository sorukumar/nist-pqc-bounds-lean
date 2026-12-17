/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import NistPQCBounds.Defs
import Mathlib.Tactic

namespace NistPQCBounds

open scoped BigOperators
open Finset

public theorem zpow_sum_rat {ι : Type*} (s : Finset ι) (f : ι → ℤ) (α : ℚ) (hα : α ≠ 0) :
    α ^ (∑ i ∈ s, f i) = ∏ i ∈ s, α ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hα, ih]

public theorem mgf_factorization {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Ω i → ℚ) (X : ∀ i, Ω i → ℤ) (α : ℚ) (hα : α ≠ 0) :
    ∑ ω : ∀ i, Ω i, prodProb p ω * α ^ (indSum X ω) = ∏ i, ratMGF (p i) (X i) α := by
  have h1 : ∀ ω : ∀ i, Ω i,
      prodProb p ω * α ^ (indSum X ω) = ∏ i : Fin n, (p i (ω i) * α ^ (X i (ω i))) := by
    intro ω
    unfold prodProb indSum
    rw [zpow_sum_rat _ _ α hα, Finset.prod_mul_distrib]
  simp_rw [h1]
  unfold ratMGF
  exact (Fintype.prod_sum (fun i x => p i x * α ^ (X i x))).symm

public theorem upper_tail_chernoff {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Ω i → ℚ) (hp : ∀ i x, 0 ≤ p i x) (X : ∀ i, Ω i → ℤ)
    (α : ℚ) (hα : 1 < α) (T : ℕ) :
    ∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ indSum X ω), prodProb p ω ≤
      α ^ (-(T : ℤ)) * ∏ i, ratMGF (p i) (X i) α := by
  have hα0 : 0 < α := by linarith
  have hαne : α ≠ 0 := ne_of_gt hα0
  have hpow_pos : 0 < α ^ (T : ℤ) := zpow_pos hα0 _
  have hprod_nn : ∀ ω : ∀ i, Ω i, 0 ≤ prodProb p ω := fun ω =>
    Finset.prod_nonneg (fun i _ => hp i (ω i))
  have hmarkov : α ^ (T : ℤ) *
      ∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ indSum X ω), prodProb p ω ≤
      ∏ i, ratMGF (p i) (X i) α := by
    rw [Finset.mul_sum, ← mgf_factorization p X α hαne]
    calc ∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ indSum X ω), α ^ (T : ℤ) * prodProb p ω
        ≤ ∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ indSum X ω),
            prodProb p ω * α ^ (indSum X ω) := by
          apply Finset.sum_le_sum
          intro ω hω
          simp only [mem_filter, mem_univ, true_and] at hω
          rw [mul_comm (α ^ (T : ℤ))]
          exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (le_of_lt hα) hω) (hprod_nn ω)
      _ ≤ ∑ ω : ∀ i, Ω i, prodProb p ω * α ^ (indSum X ω) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro ω
          exact mul_nonneg (hprod_nn ω) (le_of_lt (zpow_pos hα0 _))
  have hinv_pos : 0 ≤ α ^ (-(T : ℤ)) := le_of_lt (zpow_pos hα0 _)
  have hmul := mul_le_mul_of_nonneg_left hmarkov hinv_pos
  have hcancel : α ^ (-(T : ℤ)) * (α ^ (T : ℤ) *
      ∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ indSum X ω), prodProb p ω) =
      ∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ indSum X ω), prodProb p ω := by
    rw [← mul_assoc, ← zpow_add₀ hαne, neg_add_cancel, zpow_zero, one_mul]
  rwa [hcancel] at hmul

public theorem ratMGF_symm {β : Type*} [Fintype β] (p : β → ℚ) (X : β → ℤ) (α : ℚ)
    (σ : β → β) (hσ : Function.Involutive σ) (hp : ∀ x, p (σ x) = p x)
    (hX : ∀ x, X (σ x) = -X x) :
    ratMGF p (fun x => -X x) α = ratMGF p X α := by
  unfold ratMGF
  have hterm : ∀ x, p x * α ^ (-X x) = p (σ x) * α ^ (X (σ x)) := by
    intro x; rw [hp x, hX x]
  simp_rw [hterm]
  exact Equiv.sum_comp (hσ.toPerm σ) (fun y => p y * α ^ (X y))

public theorem rational_chernoff_mgf_independent_sum_proof {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] (p : ∀ i, Ω i → ℚ) (hp : ∀ i x, 0 ≤ p i x) (X : ∀ i, Ω i → ℤ)
    (α : ℚ) (hα : 1 < α) (T : ℕ) :
    (∑ ω : ∀ i, Ω i, prodProb p ω * α ^ (indSum X ω) = ∏ i, ratMGF (p i) (X i) α) ∧
    (∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ indSum X ω), prodProb p ω ≤
      α ^ (-(T : ℤ)) * ∏ i, ratMGF (p i) (X i) α) ∧
    (∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ |indSum X ω|), prodProb p ω ≤
      α ^ (-(T : ℤ)) * (∏ i, ratMGF (p i) (X i) α + ∏ i, ratMGF (p i) (fun x => -X i x) α)) ∧
    ((∀ i, ∃ σ : Ω i → Ω i, Function.Involutive σ ∧ (∀ x, p i (σ x) = p i x) ∧ (∀ x, X i (σ x) = -X i x)) →
      ∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ |indSum X ω|), prodProb p ω ≤
        2 * α ^ (-(T : ℤ)) * ∏ i, ratMGF (p i) (X i) α) := by
  have hαne : α ≠ 0 := ne_of_gt (by linarith)
  have hfac := mgf_factorization p X α hαne
  have hup := upper_tail_chernoff p hp X α hα T
  have hlow := upper_tail_chernoff p hp (fun i x => -X i x) α hα T
  have hprod_nn : ∀ ω : ∀ i, Ω i, 0 ≤ prodProb p ω := fun ω =>
    Finset.prod_nonneg (fun i _ => hp i (ω i))
  have htwo : ∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ |indSum X ω|), prodProb p ω ≤
      α ^ (-(T : ℤ)) * (∏ i, ratMGF (p i) (X i) α + ∏ i, ratMGF (p i) (fun x => -X i x) α) := by
    classical
    set A := univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ |indSum X ω|)
    set B := univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ indSum X ω)
    set C := univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ indSum (fun i x => -X i x) ω)
    have hsub : A ⊆ B ∪ C := by
      intro ω hω
      simp only [A, B, C, mem_filter, mem_univ, true_and, mem_union] at hω ⊢
      have hneg : indSum (fun i x => -X i x) ω = -indSum X ω := by
        unfold indSum; simp [Finset.sum_neg_distrib]
      rw [hneg]
      rcases le_abs.mp hω with h | h
      · exact Or.inl h
      · exact Or.inr h
    calc ∑ ω ∈ A, prodProb p ω
        ≤ ∑ ω ∈ B ∪ C, prodProb p ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hprod_nn ω)
      _ ≤ (∑ ω ∈ B, prodProb p ω) + (∑ ω ∈ C, prodProb p ω) := by
          have h := Finset.sum_union_inter (s₁ := B) (s₂ := C) (f := prodProb p)
          have hnn : 0 ≤ ∑ ω ∈ B ∩ C, prodProb p ω :=
            Finset.sum_nonneg (fun ω _ => hprod_nn ω)
          linarith
      _ ≤ α ^ (-(T : ℤ)) * ∏ i, ratMGF (p i) (X i) α +
          α ^ (-(T : ℤ)) * ∏ i, ratMGF (p i) (fun x => -X i x) α := add_le_add hup hlow
      _ = α ^ (-(T : ℤ)) * (∏ i, ratMGF (p i) (X i) α +
          ∏ i, ratMGF (p i) (fun x => -X i x) α) := by ring
  refine ⟨hfac, hup, htwo, ?_⟩
  intro hsym
  have heq : ∏ i, ratMGF (p i) (fun x => -X i x) α = ∏ i, ratMGF (p i) (X i) α := by
    apply Finset.prod_congr rfl
    intro i _
    obtain ⟨σ, hσ, hpσ, hXσ⟩ := hsym i
    exact ratMGF_symm (p i) (X i) α σ hσ hpσ hXσ
  calc ∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ |indSum X ω|), prodProb p ω
      ≤ α ^ (-(T : ℤ)) * (∏ i, ratMGF (p i) (X i) α + ∏ i, ratMGF (p i) (fun x => -X i x) α) := htwo
    _ = 2 * α ^ (-(T : ℤ)) * ∏ i, ratMGF (p i) (X i) α := by rw [heq]; ring

end NistPQCBounds
