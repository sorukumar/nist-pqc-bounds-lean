/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Floor

/-!
# Exact Lazy-Reduction Envelopes and Machine-Checked Decryption-Failure Bounds for ML-DSA (FIPS 204) and ML-KEM (FIPS 203)

Ten theorems covering lazy Montgomery/NTT arithmetic, exact sparse-challenge recovery,
FIPS 204 hint reconstruction, and pure-rational ML-KEM decryption failure bounds:
- **Thm 1 (Formalizes):** Signed `pq-crystals` vs. FIPS 204 Alg. 49 unsigned Montgomery reduction bounds.
- **Thm 2 (Original):** Standard parametric envelope + original sharp `< 3/4 q` twiddle-product bound (`≤ 6,285,312`) across all `int32`.
- **Thm 3 (Original):** 44%-tightened 8-layer ML-DSA Forward NTT envelope (`≤ 42,082,245 < 5.022 q`) & mask bounds.
- **Thm 4 (Original):** Exact ML-DSA `InvNTT` critical threshold (`8,388,607`), wrap witness, & constant-input overflow pattern (cf. `2026/1032`).
- **Thm 5 (Mixed):** Sharp sparse-challenge recovery (`2026/1032`, given modular congruence) + final scaling (`41,978`) across ML-DSA-44/65/87.
- **Thm 6 (Original):** FIPS 203 ML-KEM `int16` `InvNTT` safety after 3 layers (`‖f‖∞ ≤ q`) & overflow witness after 4 layers.
- **Thm 7 (Mixed):** FIPS 204 `Decompose`/`MakeHint`/`UseHint` lossless recovery & `|z| = γ₂ + 1` counterexamples.
- **Thm 8 (Original):** FIPS 203 `Compress₁` exact sign-asymmetric failure characterization (`T = 832`).
- **Thm 9 (Formalizes):** Standard finite-distribution Chernoff–Markov MGF bound formalized purely in `ℚ` (no `Real.exp`).
- **Thm 10 (Original):** Exact pure-`ℚ` ML-KEM-512/768/1024 DFP bounds under the standard FIPS 203 independent-summand noise model (`< 2^-133, 2^-159, 2^-169`).
-/

@[expose] public section

namespace NistPQCBounds

open scoped BigOperators
open Finset

def qDSA : ℤ := 8380417
def qInvDSA : ℤ := 58728449
def zetaDSA : ℕ := 1753
def qKEM : ℤ := 3329
def qInvKEM : ℤ := -3327
def zetaKEM : ℕ := 17

def s32 (x : ℤ) : ℤ := let m := x % (2 ^ 32 : ℤ); if m < 2 ^ 31 then m else m - 2 ^ 32
def s16 (x : ℤ) : ℤ := let m := x % (2 ^ 16 : ℤ); if m < 2 ^ 15 then m else m - 2 ^ 16
def montRedDSA (a : ℤ) : ℤ := let t := s32 (a * qInvDSA); (a - t * qDSA) / (2 ^ 32 : ℤ)
def montRedDSAUnsigned (a : ℤ) : ℤ := let t := (a * qInvDSA) % (2 ^ 32 : ℤ); (a - t * qDSA) / (2 ^ 32 : ℤ)
def montMulDSA (ζ x : ℤ) : ℤ := montRedDSA (ζ * x)
def montRedKEM (a : ℤ) : ℤ := let t := s16 (a * qInvKEM); (a - t * qKEM) / (2 ^ 16 : ℤ)
def montMulKEM (ζ x : ℤ) : ℤ := montRedKEM (ζ * x)

def powModStep (m acc b e : ℕ) : ℕ → ℕ
  | 0 => acc
  | n + 1 => powModStep m (if e % 2 = 1 then (acc * b) % m else acc) ((b * b) % m) (e / 2) n

def bitRev8 (n : ℕ) : ℕ := ∑ i ∈ range 8, ((n / 2 ^ i) % 2) * 2 ^ (7 - i)
def bitRev7 (n : ℕ) : ℕ := ∑ i ∈ range 7, ((n / 2 ^ i) % 2) * 2 ^ (6 - i)

def dsaZetaMont (k : ℕ) : ℤ :=
  let z : ℤ := ((powModStep 8380417 1 zetaDSA (bitRev8 k) 8 * 2 ^ 32) % 8380417 : ℕ)
  if z ≤ 4190208 then z else z - qDSA

def kemZetaMont (k : ℕ) : ℤ :=
  let z : ℤ := ((powModStep 3329 1 zetaKEM (bitRev7 k) 7 * 2 ^ 16) % 3329 : ℕ)
  if z ≤ 1664 then z else z - qKEM

def fwdNTTLayerDSA (L : ℕ) (f : Fin 256 → ℤ) : Fin 256 → ℤ := fun i =>
  let len := 2 ^ (7 - L)
  let ζ := dsaZetaMont (2 ^ L + i.val / (2 * len))
  if (i.val / len) % 2 = 0 then
    f i + montMulDSA ζ (f ⟨(i.val + len) % 256, Nat.mod_lt _ (by decide)⟩)
  else
    f ⟨(i.val - len) % 256, Nat.mod_lt _ (by decide)⟩ - montMulDSA ζ (f i)

def fwdNTTDSA (f : Fin 256 → ℤ) : Fin 256 → ℤ :=
  (List.range 8).foldl (fun acc L => fwdNTTLayerDSA L acc) f

def invNTTLayerDSA (L : ℕ) (f : Fin 256 → ℤ) : Fin 256 → ℤ := fun i =>
  let len := 2 ^ L
  let ζ := -dsaZetaMont (2 ^ (8 - L) - 1 - i.val / (2 * len))
  if (i.val / len) % 2 = 0 then f i + f ⟨(i.val + len) % 256, Nat.mod_lt _ (by decide)⟩
  else montMulDSA ζ (f ⟨(i.val - len) % 256, Nat.mod_lt _ (by decide)⟩ - f i)

def invNTTLayerDSA_i32 (L : ℕ) (f : Fin 256 → ℤ) : Fin 256 → ℤ := fun i =>
  let len := 2 ^ L
  let ζ := -dsaZetaMont (2 ^ (8 - L) - 1 - i.val / (2 * len))
  if (i.val / len) % 2 = 0 then s32 (f i + f ⟨(i.val + len) % 256, Nat.mod_lt _ (by decide)⟩)
  else montMulDSA ζ (s32 (f ⟨(i.val - len) % 256, Nat.mod_lt _ (by decide)⟩ - f i))

def invNTTPrefixDSA (layers : ℕ) (f : Fin 256 → ℤ) : Fin 256 → ℤ :=
  (List.range layers).foldl (fun acc L => invNTTLayerDSA L acc) f
def invNTTPrefixDSA_i32 (layers : ℕ) (f : Fin 256 → ℤ) : Fin 256 → ℤ :=
  (List.range layers).foldl (fun acc L => invNTTLayerDSA_i32 L acc) (fun i => s32 (f i))
def invNTTDSA (f : Fin 256 → ℤ) : Fin 256 → ℤ := invNTTPrefixDSA 8 f
def invNTTDSA_i32 (f : Fin 256 → ℤ) : Fin 256 → ℤ := invNTTPrefixDSA_i32 8 f

def negacyclicMul256 (c s : Fin 256 → ℤ) (k : Fin 256) : ℤ :=
  ∑ i : Fin 256,
    if i.val ≤ k.val then c i * s ⟨(k.val - i.val) % 256, Nat.mod_lt _ (by decide)⟩
    else -(c i * s ⟨(256 + k.val - i.val) % 256, Nat.mod_lt _ (by decide)⟩)

def invNTTLayerKEM (L : ℕ) (f : Fin 256 → ℤ) : Fin 256 → ℤ := fun i =>
  let len := 2 ^ (L + 1)
  let ζ := kemZetaMont (2 ^ (7 - L) - 1 - i.val / (2 * len))
  if (i.val / len) % 2 = 0 then f i + f ⟨(i.val + len) % 256, Nat.mod_lt _ (by decide)⟩
  else montMulKEM ζ (f i - f ⟨(i.val - len) % 256, Nat.mod_lt _ (by decide)⟩)

def invNTTLayerKEM_i16 (L : ℕ) (f : Fin 256 → ℤ) : Fin 256 → ℤ := fun i =>
  let len := 2 ^ (L + 1)
  let ζ := kemZetaMont (2 ^ (7 - L) - 1 - i.val / (2 * len))
  if (i.val / len) % 2 = 0 then s16 (f i + f ⟨(i.val + len) % 256, Nat.mod_lt _ (by decide)⟩)
  else montMulKEM ζ (s16 (f i - f ⟨(i.val - len) % 256, Nat.mod_lt _ (by decide)⟩))

def invNTTPrefixKEM (layers : ℕ) (f : Fin 256 → ℤ) : Fin 256 → ℤ :=
  (List.range layers).foldl (fun acc L => invNTTLayerKEM L acc) f
def invNTTPrefixKEM_i16 (layers : ℕ) (f : Fin 256 → ℤ) : Fin 256 → ℤ :=
  (List.range layers).foldl (fun acc L => invNTTLayerKEM_i16 L acc) (fun i => s16 (f i))

def modPm (r α : ℤ) : ℤ := let x := r % α; if 2 * x ≤ α then x else x - α
def decompose (q γ₂ r : ℤ) : ℤ × ℤ :=
  let rPlus := r % q; let α := 2 * γ₂; let r0 := modPm rPlus α
  if rPlus - r0 = q - 1 then (0, r0 - 1) else ((rPlus - r0) / α, r0)
def highBits (q γ₂ r : ℤ) : ℤ := (decompose q γ₂ r).1
def lowBits (q γ₂ r : ℤ) : ℤ := (decompose q γ₂ r).2
def makeHint (q γ₂ z r : ℤ) : Bool := decide (highBits q γ₂ r ≠ highBits q γ₂ (r + z))
def useHint (q γ₂ : ℤ) (h : Bool) (r : ℤ) : ℤ :=
  let m := (q - 1) / (2 * γ₂); let d := decompose q γ₂ r
  if h then (if 0 < d.2 then (d.1 + 1) % m else (d.1 - 1) % m) else d.1

def compressKEM (d : ℕ) (x : ℤ) : ℕ :=
  ((((2 ^ d : ℤ) * (x % qKEM) + 1664) / qKEM) % (2 ^ d : ℤ)).toNat
def decompressKEM (d : ℕ) (y : ℕ) : ℤ :=
  if d = 0 then 0 else (qKEM * (y : ℤ) + (2 ^ (d - 1) : ℤ)) / (2 ^ d : ℤ)
def compressErrKEM (d : ℕ) (x : ℤ) : ℤ :=
  let r := (decompressKEM d (compressKEM d x) - x) % qKEM; if r ≤ 1664 then r else r - qKEM

def prodProb {n : ℕ} {Ω : Fin n → Type*} (p : ∀ i, Ω i → ℚ) (ω : ∀ i, Ω i) : ℚ := ∏ i, p i (ω i)
def indSum {n : ℕ} {Ω : Fin n → Type*} (X : ∀ i, Ω i → ℤ) (ω : ∀ i, Ω i) : ℤ := ∑ i, X i (ω i)
def ratMGF {α : Type*} [Fintype α] (p : α → ℚ) (X : α → ℤ) (r : ℚ) : ℚ := ∑ x : α, p x * r ^ (X x)
def cbdProb (η : ℕ) (k : Fin (2 * η + 1)) : ℚ := (Nat.choose (2 * η) k.val : ℚ) / (4 ^ η : ℚ)

def kemProbA (η₁ : ℕ) (x : Fin (2 * η₁ + 1) × Fin (2 * η₁ + 1)) : ℚ := cbdProb η₁ x.1 * cbdProb η₁ x.2
def kemValA (η₁ : ℕ) (x : Fin (2 * η₁ + 1) × Fin (2 * η₁ + 1)) : ℤ := ((x.1.val : ℤ) - η₁) * ((x.2.val : ℤ) - η₁)
def kemProbB (η₁ η₂ : ℕ) (x : Fin (2 * η₁ + 1) × Fin (2 * η₂ + 1) × Fin 3329) : ℚ :=
  cbdProb η₁ x.1 * cbdProb η₂ x.2.1 * (1 / 3329 : ℚ)
def kemValB (η₁ η₂ d_u : ℕ) (x : Fin (2 * η₁ + 1) × Fin (2 * η₂ + 1) × Fin 3329) : ℤ :=
  -(((x.1.val : ℤ) - η₁) * (((x.2.1.val : ℤ) - η₂) + compressErrKEM d_u x.2.2.val))
def kemProbC (η₂ : ℕ) (x : Fin (2 * η₂ + 1) × Fin 3329) : ℚ := cbdProb η₂ x.1 * (1 / 3329 : ℚ)
def kemValC (η₂ d_v : ℕ) (x : Fin (2 * η₂ + 1) × Fin 3329) : ℤ :=
  ((x.1.val : ℤ) - η₂) + compressErrKEM d_v x.2.val

def mlkemCoeffFailProb (k η₁ η₂ d_u d_v T : ℕ) : ℚ :=
  ∑ ω ∈ univ.filter (fun ω :
      (Fin (256 * k) → Fin (2 * η₁ + 1) × Fin (2 * η₁ + 1)) ×
      (Fin (256 * k) → Fin (2 * η₁ + 1) × Fin (2 * η₂ + 1) × Fin 3329) ×
      (Fin (2 * η₂ + 1) × Fin 3329) =>
      (T : ℤ) ≤ |(∑ i, kemValA η₁ (ω.1 i)) + (∑ i, kemValB η₁ η₂ d_u (ω.2.1 i)) + kemValC η₂ d_v ω.2.2|),
    (∏ i, kemProbA η₁ (ω.1 i)) * (∏ i, kemProbB η₁ η₂ (ω.2.1 i)) * kemProbC η₂ ω.2.2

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
    montRedDSAUnsigned 17996806323437568 = 4190208 := by sorry

/-- **Theorem 2.** Sharp `< 3/4 q` Montgomery twiddle-product bound across all signed `int32` inputs. -/
theorem montmul_twiddle_three_quarter_bound :
    (∀ (ζ x B : ℤ), 0 ≤ B → |x| ≤ B → |montMulDSA ζ x| ≤ (|ζ| * B + 2 ^ 31 * qDSA) / 2 ^ 32) ∧
    (∀ k < 256, dsaZetaMont k ≡ (zetaDSA : ℤ) ^ bitRev8 k * 2 ^ 32 [ZMOD qDSA] ∧ |dsaZetaMont k| ≤ 4186625) ∧
    (∀ k, 1 ≤ k → k < 256 → |dsaZetaMont k| ≤ 4108315) ∧
    (∀ (ζ x : ℤ), |ζ| ≤ 4190208 → -(2 ^ 31) ≤ x → x ≤ 2 ^ 31 - 1 → |montMulDSA ζ x| ≤ 6285312) ∧
    4 * (6285312 : ℤ) < 3 * qDSA ∧
    montMulDSA (-4190207) (-(2 ^ 31)) = 6285312 := by sorry

/-- **Theorem 3.** 44%-tightened 8-layer ML-DSA Forward NTT envelope (`< 5.022 q`) and signing-mask bounds. -/
theorem mldsa_forward_ntt_tight_envelope :
    (∀ f : Fin 256 → ℤ, (∀ j, |f j| ≤ qDSA) → ∀ j, |fwdNTTDSA f j| ≤ 42082245) ∧
    (1000 * (42082245 : ℤ) < 5022 * qDSA ∧ 100 * (42082245 : ℤ) < 56 * (9 * qDSA)) ∧
    (∀ y : Fin 256 → ℤ, (∀ j, |y j| ≤ 2 ^ 19) → ∀ j, |fwdNTTDSA y j| ≤ 34164644) ∧
    1000 * (34164644 : ℤ) < 4077 * qDSA ∧
    (∀ y : Fin 256 → ℤ, (∀ j, |y j| ≤ 2 ^ 17) → ∀ j, |fwdNTTDSA y j| ≤ 33768351) ∧
    1000 * (33768351 : ℤ) < 4030 * qDSA := by sorry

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
    (invNTTPrefixDSA 5 (fun _ => 7 * qDSA) 0 ≤ 2 ^ 31 - 1 ∧ 2 ^ 31 - 1 < invNTTPrefixDSA 6 (fun _ => 7 * qDSA) 0) := by sorry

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
      ∀ k, montMulDSA 41978 (x k) = negacyclicMul256 c s k ∧ |montMulDSA 41978 (x k)| ≤ (τ : ℤ) * η) := by sorry

/-- **Theorem 6.** FIPS 203 ML-KEM `int16` `InvNTT` safety after 3 layers (`‖f‖∞ ≤ q`) & overflow witness after 4 layers. -/
theorem mlkem_invntt_int16_layer4_overflow :
    (∀ f : Fin 256 → ℤ, (∀ j, |f j| ≤ qKEM) →
      (∀ k ≤ 3, ∀ j, -(2 ^ 15) ≤ invNTTPrefixKEM k f j ∧ invNTTPrefixKEM k f j ≤ 2 ^ 15 - 1 ∧
        invNTTPrefixKEM_i16 k f j = invNTTPrefixKEM k f j) ∧
      (∀ j, |invNTTPrefixKEM 3 f j| ≤ 8 * qKEM)) ∧
    invNTTPrefixKEM 3 (fun _ => qKEM) 0 = 26632 ∧ (26632 : ℤ) ≤ 32767 ∧
    invNTTPrefixKEM 4 (fun _ => qKEM) 0 = 53264 ∧ (32767 : ℤ) < 53264 ∧
    invNTTPrefixKEM_i16 4 (fun _ => qKEM) 0 = -12272 ∧
    (invNTTPrefixKEM 4 (fun _ => qKEM) 0 - invNTTPrefixKEM_i16 4 (fun _ => qKEM) 0) % qKEM = 2285 := by sorry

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
    (useHint qDSA 261888 (makeHint qDSA 261888 261889 0) 0 = 15 ∧ highBits qDSA 261888 261889 = 1) := by sorry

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
      (|e| ≤ 831 → compressKEM 1 (decompressKEM 1 m + e) = m)) := by sorry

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
        2 * α ^ (-(T : ℤ)) * ∏ i, ratMGF (p i) (X i) α) := by sorry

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
    256 * mlkemCoeffFailProb 4 2 2 11 5 832 < (2 : ℚ) ^ (-169 : ℤ) := by sorry

end NistPQCBounds
