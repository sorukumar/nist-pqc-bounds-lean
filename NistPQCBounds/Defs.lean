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
# Core Definitions (shared with `Challenge.lean`)

Exact mirror of all definitions used in the ten theorem statements of `Challenge.lean`.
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

end NistPQCBounds
