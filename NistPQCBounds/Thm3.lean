/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import NistPQCBounds.Defs
public import NistPQCBounds.Thm2
import Mathlib.Tactic

namespace NistPQCBounds

theorem fwdNTTLayerDSA_step (L : ℕ) (hL : L < 8) (B : ℤ) (hB : 0 ≤ B)
    (f : Fin 256 → ℤ) (hf : ∀ j, |f j| ≤ B) :
    ∀ i : Fin 256, |fwdNTTLayerDSA L f i| ≤ B + (4186625 * B + 2 ^ 31 * qDSA) / 2 ^ 32 := by
  intro i
  unfold fwdNTTLayerDSA
  dsimp only
  have hm_lt : 2 ^ L + i.val / (2 * 2 ^ (7 - L)) < 256 := by
    have hmul : 2 ^ L * (2 * 2 ^ (7 - L)) = 256 := by
      have h1 : 2 ^ L * 2 ^ (7 - L) = 2 ^ 7 := by rw [← pow_add]; congr 1; omega
      linarith
    have hdiv : i.val / (2 * 2 ^ (7 - L)) < 2 ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have hi := i.isLt
      linarith
    have h2L : 2 ^ L ≤ 128 := by
      calc 2 ^ L ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 128 := by norm_num
    omega
  have hζ : |dsaZetaMont (2 ^ L + i.val / (2 * 2 ^ (7 - L)))| ≤ 4186625 :=
    dsaZetaMont_bound_all _ hm_lt
  have hmont : ∀ j : Fin 256,
      |montMulDSA (dsaZetaMont (2 ^ L + i.val / (2 * 2 ^ (7 - L)))) (f j)| ≤
        (4186625 * B + 2 ^ 31 * qDSA) / 2 ^ 32 := by
    intro j
    have h1 := montMulDSA_abs_bound (dsaZetaMont (2 ^ L + i.val / (2 * 2 ^ (7 - L)))) (f j) B hB (hf j)
    have h2 : |dsaZetaMont (2 ^ L + i.val / (2 * 2 ^ (7 - L)))| * B + 2 ^ 31 * qDSA ≤
        4186625 * B + 2 ^ 31 * qDSA := by nlinarith
    exact le_trans h1 (Int.ediv_le_ediv (by norm_num) h2)
  split_ifs
  · calc |f i + montMulDSA _ (f _)|
        ≤ |f i| + |montMulDSA _ (f _)| := abs_add_le _ _
      _ ≤ B + (4186625 * B + 2 ^ 31 * qDSA) / 2 ^ 32 := add_le_add (hf i) (hmont _)
  · calc |f _ - montMulDSA _ (f i)|
        ≤ |f _| + |montMulDSA _ (f i)| := abs_sub _ _
      _ ≤ B + (4186625 * B + 2 ^ 31 * qDSA) / 2 ^ 32 := add_le_add (hf _) (hmont i)

theorem fwdNTTLayerDSA_step_le (L : ℕ) (hL : L < 8) (B B' : ℤ) (hB : 0 ≤ B)
    (hstep : B + (4186625 * B + 2 ^ 31 * qDSA) / 2 ^ 32 ≤ B')
    (f : Fin 256 → ℤ) (hf : ∀ j, |f j| ≤ B) :
    ∀ i : Fin 256, |fwdNTTLayerDSA L f i| ≤ B' :=
  fun i => le_trans (fwdNTTLayerDSA_step L hL B hB f hf i) hstep

theorem fwdNTTDSA_unfold (f : Fin 256 → ℤ) :
    fwdNTTDSA f =
      fwdNTTLayerDSA 7 (fwdNTTLayerDSA 6 (fwdNTTLayerDSA 5 (fwdNTTLayerDSA 4
        (fwdNTTLayerDSA 3 (fwdNTTLayerDSA 2 (fwdNTTLayerDSA 1 (fwdNTTLayerDSA 0 f))))))) := by
  rfl

public theorem mldsa_forward_ntt_tight_envelope_proof :
    (∀ f : Fin 256 → ℤ, (∀ j, |f j| ≤ qDSA) → ∀ j, |fwdNTTDSA f j| ≤ 42082245) ∧
    (1000 * (42082245 : ℤ) < 5022 * qDSA ∧ 100 * (42082245 : ℤ) < 56 * (9 * qDSA)) ∧
    (∀ y : Fin 256 → ℤ, (∀ j, |y j| ≤ 2 ^ 19) → ∀ j, |fwdNTTDSA y j| ≤ 34164644) ∧
    1000 * (34164644 : ℤ) < 4077 * qDSA ∧
    (∀ y : Fin 256 → ℤ, (∀ j, |y j| ≤ 2 ^ 17) → ∀ j, |fwdNTTDSA y j| ≤ 33768351) ∧
    1000 * (33768351 : ℤ) < 4030 * qDSA := by
  refine ⟨?_, ⟨by decide, by decide⟩, ?_, by decide, ?_, by decide⟩
  · intro f hf
    rw [fwdNTTDSA_unfold]
    have h1 := fwdNTTLayerDSA_step_le 0 (by omega) qDSA 12578794 (by decide) (by decide) f hf
    have h2 := fwdNTTLayerDSA_step_le 1 (by omega) 12578794 16781263 (by decide) (by decide) _ h1
    have h3 := fwdNTTLayerDSA_step_le 2 (by omega) 16781263 20987829 (by decide) (by decide) _ h2
    have h4 := fwdNTTLayerDSA_step_le 3 (by omega) 20987829 25198495 (by decide) (by decide) _ h3
    have h5 := fwdNTTLayerDSA_step_le 4 (by omega) 25198495 29413266 (by decide) (by decide) _ h4
    have h6 := fwdNTTLayerDSA_step_le 5 (by omega) 29413266 33632145 (by decide) (by decide) _ h5
    have h7 := fwdNTTLayerDSA_step_le 6 (by omega) 33632145 37855137 (by decide) (by decide) _ h6
    exact fwdNTTLayerDSA_step_le 7 (by omega) 37855137 42082245 (by decide) (by decide) _ h7
  · intro y hy
    rw [fwdNTTDSA_unfold]
    have h1 := fwdNTTLayerDSA_step_le 0 (by omega) (2 ^ 19) 4715007 (by decide) (by decide) y hy
    have h2 := fwdNTTLayerDSA_step_le 1 (by omega) 4715007 8909811 (by decide) (by decide) _ h1
    have h3 := fwdNTTLayerDSA_step_le 2 (by omega) 8909811 13108704 (by decide) (by decide) _ h2
    have h4 := fwdNTTLayerDSA_step_le 3 (by omega) 13108704 17311690 (by decide) (by decide) _ h3
    have h5 := fwdNTTLayerDSA_step_le 4 (by omega) 17311690 21518773 (by decide) (by decide) _ h4
    have h6 := fwdNTTLayerDSA_step_le 5 (by omega) 21518773 25729957 (by decide) (by decide) _ h5
    have h7 := fwdNTTLayerDSA_step_le 6 (by omega) 25729957 29945246 (by decide) (by decide) _ h6
    exact fwdNTTLayerDSA_step_le 7 (by omega) 29945246 34164644 (by decide) (by decide) _ h7
  · intro y hy
    rw [fwdNTTDSA_unfold]
    have h1 := fwdNTTLayerDSA_step_le 0 (by omega) (2 ^ 17) 4321408 (by decide) (by decide) y hy
    have h2 := fwdNTTLayerDSA_step_le 1 (by omega) 4321408 8515828 (by decide) (by decide) _ h1
    have h3 := fwdNTTLayerDSA_step_le 2 (by omega) 8515828 12714337 (by decide) (by decide) _ h2
    have h4 := fwdNTTLayerDSA_step_le 3 (by omega) 12714337 16916939 (by decide) (by decide) _ h3
    have h5 := fwdNTTLayerDSA_step_le 4 (by omega) 16916939 21123637 (by decide) (by decide) _ h4
    have h6 := fwdNTTLayerDSA_step_le 5 (by omega) 21123637 25334436 (by decide) (by decide) _ h5
    have h7 := fwdNTTLayerDSA_step_le 6 (by omega) 25334436 29549339 (by decide) (by decide) _ h6
    exact fwdNTTLayerDSA_step_le 7 (by omega) 29549339 33768351 (by decide) (by decide) _ h7

end NistPQCBounds
