/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import NistPQCBounds.Defs
import NistPQCBounds.Thm1
import NistPQCBounds.Thm2
import NistPQCBounds.Thm3
import NistPQCBounds.Thm4
import NistPQCBounds.Thm5
import NistPQCBounds.Thm6
import NistPQCBounds.Thm7
import NistPQCBounds.Thm8
import NistPQCBounds.Thm9
import NistPQCBounds.Thm10

/-!
# Complete Machine-Checked Proofs for `nist-pqc-bounds-lean`

Exports all ten theorems from `Challenge.lean` with complete proofs containing no placeholders,
relying strictly on standard Lean/Mathlib foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace NistPQCBounds

open scoped BigOperators
open Finset

/-- **Theorem 1.** Exact bounds for signed `pq-crystals` vs. FIPS 204 Algorithm 49 unsigned Montgomery reduction. -/
theorem montgomery_reduce_dsa_exact_bounds :
    (qDSA * qInvDSA) % (2 ^ 32 : ℤ) = 1 ∧
    (∀ a : ℤ, montRedDSA a * 2 ^ 32 ≡ a [ZMOD qDSA]) ∧
    (∀ a : ℤ, |a| < 2 ^ 31 * qDSA → |montRedDSA a| ≤ qDSA - 1) ∧
    (montRedDSA (2 ^ 31 * qDSA - 2 ^ 32) = qDSA - 1 ∧ |2 ^ 31 * qDSA - 2 ^ 32| < 2 ^ 31 * qDSA) ∧
    montRedDSA (2 ^ 31 * qDSA) = qDSA ∧
    (∀ a : ℤ, |a| ≤ 2 ^ 31 * qDSA →
      montRedDSAUnsigned a * 2 ^ 32 ≡ a [ZMOD qDSA] ∧
      -(12570625 : ℤ) ≤ montRedDSAUnsigned a ∧ montRedDSAUnsigned a ≤ 4190208) ∧
    montRedDSAUnsigned (-17996806331817985) = -12570625 ∧
    montRedDSAUnsigned 17996806323437568 = 4190208 :=
  montgomery_reduce_dsa_exact_bounds_proof

/-- **Theorem 2.** Sharp `< 3/4 q` Montgomery twiddle-product bound across all signed `int32` inputs. -/
theorem montmul_twiddle_three_quarter_bound :
    (∀ (ζ x B : ℤ), 0 ≤ B → |x| ≤ B → |montMulDSA ζ x| ≤ (|ζ| * B + 2 ^ 31 * qDSA) / 2 ^ 32) ∧
    (∀ k < 256, dsaZetaMont k ≡ (zetaDSA : ℤ) ^ bitRev8 k * 2 ^ 32 [ZMOD qDSA] ∧ |dsaZetaMont k| ≤ 4186625) ∧
    (∀ k, 1 ≤ k → k < 256 → |dsaZetaMont k| ≤ 4108315) ∧
    (∀ (ζ x : ℤ), |ζ| ≤ 4190208 → -(2 ^ 31) ≤ x → x ≤ 2 ^ 31 - 1 → |montMulDSA ζ x| ≤ 6285312) ∧
    4 * (6285312 : ℤ) < 3 * qDSA ∧
    montMulDSA (-4190207) (-(2 ^ 31)) = 6285312 :=
  montmul_twiddle_three_quarter_bound_proof

/-- **Theorem 3.** 44%-tightened 8-layer ML-DSA Forward NTT envelope (`< 5.022 q`) and signing-mask bounds. -/
theorem mldsa_forward_ntt_tight_envelope :
    (∀ f : Fin 256 → ℤ, (∀ j, |f j| ≤ qDSA) → ∀ j, |fwdNTTDSA f j| ≤ 42082245) ∧
    (1000 * (42082245 : ℤ) < 5022 * qDSA ∧ 100 * (42082245 : ℤ) < 56 * (9 * qDSA)) ∧
    (∀ y : Fin 256 → ℤ, (∀ j, |y j| ≤ 2 ^ 19) → ∀ j, |fwdNTTDSA y j| ≤ 34164644) ∧
    1000 * (34164644 : ℤ) < 4077 * qDSA ∧
    (∀ y : Fin 256 → ℤ, (∀ j, |y j| ≤ 2 ^ 17) → ∀ j, |fwdNTTDSA y j| ≤ 33768351) ∧
    1000 * (33768351 : ℤ) < 4030 * qDSA :=
  mldsa_forward_ntt_tight_envelope_proof

/-- **Theorem 4.** ML-DSA `InvNTT` exact critical threshold `B_crit = 8,388,607`, wrap witness, & constant-input overflow pattern (cf. `ePrint 2026/1032`). -/
theorem mldsa_invntt_critical_threshold_and_overflow_witness :
    (∀ f : Fin 256 → ℤ, (∀ j, |f j| ≤ 8388607) →
      (∀ k ≤ 8, ∀ j, -(2 ^ 31) ≤ invNTTPrefixDSA k f j ∧ invNTTPrefixDSA k f j ≤ 2 ^ 31 - 1) ∧
      invNTTDSA_i32 f = invNTTDSA f ∧ |invNTTDSA f 0| ≤ 2147483392 ∧
      (∀ j : Fin 256, j ≠ 0 → |invNTTDSA f j| ≤ 804519936)) ∧
    (invNTTDSA (fun _ => 8388608) 0 = 2147483648 ∧
      invNTTDSA_i32 (fun _ => 8388608) 0 = -(2 ^ 31) ∧
      (invNTTDSA (fun _ => 8388608) 0 - invNTTDSA_i32 (fun _ => 8388608) 0) % qDSA = 4193792) ∧
    (invNTTPrefixDSA 6 (fun _ => 4 * qDSA) 0 ≤ 2 ^ 31 - 1 ∧ 2 ^ 31 - 1 < invNTTPrefixDSA 7 (fun _ => 4 * qDSA) 0) ∧
    (invNTTPrefixDSA 5 (fun _ => 5 * qDSA) 0 ≤ 2 ^ 31 - 1 ∧ 2 ^ 31 - 1 < invNTTPrefixDSA 6 (fun _ => 5 * qDSA) 0) ∧
    (invNTTPrefixDSA 5 (fun _ => 7 * qDSA) 0 ≤ 2 ^ 31 - 1 ∧ 2 ^ 31 - 1 < invNTTPrefixDSA 6 (fun _ => 7 * qDSA) 0) :=
  mldsa_invntt_critical_threshold_and_overflow_witness_proof

/-- **Theorem 5.** Sharp sparse-challenge exact-integer recovery (given modular congruence) & final `InvNTT` scaling (`41,978`) across ML-DSA-44/65/87. -/
theorem mldsa_sparse_challenge_exact_recovery_sharp :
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
      ∀ k, montMulDSA 41978 (x k) = negacyclicMul256 c s k ∧ |montMulDSA 41978 (x k)| ≤ (τ : ℤ) * η) :=
  mldsa_sparse_challenge_exact_recovery_sharp_proof

/-- **Theorem 6.** FIPS 203 ML-KEM `int16` `InvNTT` safety after 3 layers (`‖f‖∞ ≤ q`) & overflow witness after 4 layers. -/
theorem mlkem_invntt_int16_layer4_overflow :
    (∀ f : Fin 256 → ℤ, (∀ j, |f j| ≤ qKEM) →
      (∀ k ≤ 3, ∀ j, -(2 ^ 15) ≤ invNTTPrefixKEM k f j ∧ invNTTPrefixKEM k f j ≤ 2 ^ 15 - 1 ∧
        invNTTPrefixKEM_i16 k f j = invNTTPrefixKEM k f j) ∧
      (∀ j, |invNTTPrefixKEM 3 f j| ≤ 8 * qKEM)) ∧
    invNTTPrefixKEM 3 (fun _ => qKEM) 0 = 26632 ∧ (26632 : ℤ) ≤ 32767 ∧
    invNTTPrefixKEM 4 (fun _ => qKEM) 0 = 53264 ∧ (32767 : ℤ) < 53264 ∧
    invNTTPrefixKEM_i16 4 (fun _ => qKEM) 0 = -12272 ∧
    (invNTTPrefixKEM 4 (fun _ => qKEM) 0 - invNTTPrefixKEM_i16 4 (fun _ => qKEM) 0) % qKEM = 2285 :=
  mlkem_invntt_int16_layer4_overflow_proof

/-- **Theorem 7.** FIPS 204 `Decompose`/`MakeHint`/`UseHint` lossless recovery & sharp `|z| = γ₂ + 1` counterexamples. -/
theorem mldsa_decompose_makehint_usehint_lossless_and_sharp :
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
    (useHint qDSA 261888 (makeHint qDSA 261888 261889 0) 0 = 15 ∧ highBits qDSA 261888 261889 = 1) :=
  mldsa_decompose_makehint_usehint_lossless_and_sharp_proof

/-- **Theorem 8.** Exact sign-asymmetric failure characterization for FIPS 203 `Compress₁` (`T = 832`). -/
theorem mlkem_compress1_asymmetric_failure_threshold :
    decompressKEM 1 0 = 0 ∧ decompressKEM 1 1 = 1665 ∧
    (∀ z : ℤ, 0 ≤ z → z < qKEM → (compressKEM 1 z : ℤ) = ((2 * (z : ℚ) / (qKEM : ℚ) + 1 / 2).floor) % 2) ∧
    (∀ e : ℤ, |e| ≤ 1664 → (compressKEM 1 (decompressKEM 1 0 + e) ≠ 0 ↔ e ≥ 833 ∨ e ≤ -833)) ∧
    (∀ e : ℤ, |e| ≤ 1664 → (compressKEM 1 (decompressKEM 1 1 + e) ≠ 1 ↔ e ≥ 832 ∨ e ≤ -833)) ∧
    (compressKEM 1 (decompressKEM 1 1 + 832) = 0 ∧
      compressKEM 1 (decompressKEM 1 1 + (-832)) = 1 ∧
      compressKEM 1 (decompressKEM 1 0 + 832) = 0) ∧
    (∀ m : ℕ, (m = 0 ∨ m = 1) → ∀ e : ℤ, |e| ≤ 1664 →
      (compressKEM 1 (decompressKEM 1 m + e) ≠ m → |e| ≥ 832) ∧
      (|e| ≤ 831 → compressKEM 1 (decompressKEM 1 m + e) = m)) :=
  mlkem_compress1_asymmetric_failure_threshold_proof

/-- **Theorem 9.** Standard finite-distribution Chernoff–Markov MGF inequality for independent sums, formalized purely in `ℚ` (no `Real.exp`). -/
theorem rational_chernoff_mgf_independent_sum {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Ω i → ℚ) (hp : ∀ i x, 0 ≤ p i x) (X : ∀ i, Ω i → ℤ) (α : ℚ) (hα : 1 < α) (T : ℕ) :
    (∑ ω : ∀ i, Ω i, prodProb p ω * α ^ (indSum X ω) = ∏ i, ratMGF (p i) (X i) α) ∧
    (∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ indSum X ω), prodProb p ω ≤
      α ^ (-(T : ℤ)) * ∏ i, ratMGF (p i) (X i) α) ∧
    (∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ |indSum X ω|), prodProb p ω ≤
      α ^ (-(T : ℤ)) * (∏ i, ratMGF (p i) (X i) α + ∏ i, ratMGF (p i) (fun x => -X i x) α)) ∧
    ((∀ i, ∃ σ : Ω i → Ω i, Function.Involutive σ ∧ (∀ x, p i (σ x) = p i x) ∧ (∀ x, X i (σ x) = -X i x)) →
      ∑ ω ∈ univ.filter (fun ω : ∀ i, Ω i => (T : ℤ) ≤ |indSum X ω|), prodProb p ω ≤
        2 * α ^ (-(T : ℤ)) * ∏ i, ratMGF (p i) (X i) α) :=
  rational_chernoff_mgf_independent_sum_proof p hp X α hα T

/-- **Theorem 10.** Exact pure-`ℚ` ML-KEM-512/768/1024 DFP bounds under the standard FIPS 203 independent-summand noise model and 256-coefficient union bound. -/
theorem mlkem_512_768_1024_certified_dfp_bounds :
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
  mlkem_512_768_1024_certified_dfp_bounds_proof

end NistPQCBounds
