# Exact Lazy-Reduction Envelopes and Machine-Checked Decryption-Failure Bounds for ML-DSA (FIPS 204) and ML-KEM (FIPS 203)

**Author:** Saurabh Kumar (ORCID: 0009-0004-7944-3492)  
**Lean 4 Formalization:** `nist-pqc-bounds-lean` (Lean `v4.35.0` + Mathlib)

---

## Abstract

Implementations of NIST's standardized lattice-based post-quantum cryptosystems—**ML-DSA** ([FIPS 204](https://doi.org/10.6028/NIST.FIPS.204), $q = 8{,}380{,}417$) and **ML-KEM** ([FIPS 203](https://doi.org/10.6028/NIST.FIPS.203), $q = 3{,}329$)—depend critically on two distinct layers of arithmetic analysis: (i) **lazy modular reduction placement** inside fixed-width `int32`/`int16` Number Theoretic Transform (NTT) pipelines, where omitting a single reduction can pass Known Answer Tests (KATs) while introducing silent integer wrap-around (as recently demonstrated in `wolfSSL` by Lee, Lim, and Yoon, [ePrint 2026/1032](https://eprint.iacr.org/2026/1032)), and (ii) **exact decryption and hint-reconstruction correctness bounds**, including ML-KEM's cryptographically negligible decryption failure probabilities (DFP).

This paper accompanies a complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization proving **ten machine-checked theorems** over exact integers (`ℤ`) and rationals (`ℚ`)—with **no `Real.exp`, no floating-point rounding, no Gaussian approximation, and no unformalized arithmetic assumptions** (no theorem depends on the primality of $q$). Of the ten compared theorems, **two formalize reference or standard results** (Theorem 1: signed vs. unsigned ML-DSA Montgomery reduction; Theorem 9: the standard finite-distribution Chernoff–Markov MGF bound formalized purely in `ℚ`), **two combine formalizations of `ePrint 2026/1032` and FIPS 204 with original sharp boundary witnesses** (Theorems 5 and 7), and **six are original theorems** (Theorems 2, 3, 4, 6, 8, and 10, noting that conjunct 1 of Theorem 2 is the standard parametric Montgomery envelope while the sharp `< 3/4 q` bound and attainment witness are original).

In the course of formalizing these bounds, three subtle edge cases surfaced and are proved cleanly:
1. **Sign-asymmetric `Compress₁` failure in FIPS 203 (Theorem 8):** Because $q = 3329$ is odd and $\mathrm{Decompress}_1(1) = 1665$, message bit $m = 0$ fails iff $|e| \ge 833$, whereas $m = 1$ fails iff $e \ge 832 \lor e \le -833$—specifically, $e = +832$ fails while $e = -832$ succeeds! Thus $|e| \ge 832$ is a conservative sufficient failure trigger (exact worst-case threshold $T = 832$), not a symmetric equivalence for $m = 1$.
2. **Inter-layer feedback growth in 8-layer ML-DSA Forward NTT (Theorem 3):** Propagating the sharp twiddle bound across all 8 layers tightens the classical $9q$ bound by **> 44%** to $42{,}082{,}245 < 5.022 q$ for $|f_j| \le q$, while revealing that for signing mask $|y_j| \le 2^{19}$, inter-layer growth lifts the sound bound from the naive single-layer estimate $2^{19} + 8 t(2^{19}) \approx 4.063 q$ to $34{,}164{,}644 < 4.077 q$.
3. **Rounding asymmetry of FIPS 203 `Compress_d` error distributions (Theorem 10):** Under FIPS 203 round-half-up ($\lceil x \rfloor = \lfloor x + 1/2 \rfloor$), $\Psi_{d_u}$ and $\Psi_{d_v}$ are slightly asymmetric (e.g., for $d_u = 10$, error $-2$ occurs $128$ times while $+2$ occurs $129$ times). While multiplying by symmetric $s_i \sim \mathrm{CBD}_{\eta_1}$ restores exact symmetry for Term B, Term C ($e_2 + c_v$) remains asymmetric, making the two-sided rational MGF inequality of Theorem 9 strictly necessary for a sound DFP proof.

---

## 1. Exact Signed Montgomery Arithmetic and ML-DSA Forward NTT Envelopes (Theorems 1–3)

### 1.1 Theorem 1 (`NistPQCBounds.montgomery_reduce_dsa_exact_bounds` — Formalizes)
Let $q = 8{,}380{,}417$, $R = 2^{32}$, and $q_{\text{inv}} = 58{,}728{,}449$, satisfying $q \cdot q_{\text{inv}} \equiv 1 \pmod{2^{32}}$. Define two's-complement 32-bit wrap `s32(x) ∈ [-2^31, 2^31 - 1]` with `s32(x) ≡ x (mod 2^32)`, signed `pq-crystals` Montgomery reduction
$$\mathrm{montRedDSA}(a) = \frac{a - \mathrm{s32}(a \cdot q_{\text{inv}}) \cdot q}{2^{32}},$$
and FIPS 204 Algorithm 49's unsigned variant using $t_u = (a \cdot q_{\text{inv}}) \bmod 2^{32} \in [0, 2^{32} - 1]$.

**Proof structure (`NistPQCBounds/Thm1.lean`).**
Since $t \equiv a \cdot q_{\text{inv}} \pmod{2^{32}}$ and $q_{\text{inv}} q \equiv 1 \pmod{2^{32}}$, $2^{32} \mid (a - t q)$ identically, giving exact integer equality $r \cdot 2^{32} = a - t q$ and therefore $r \cdot 2^{32} \equiv a \pmod q$. For signed `t ∈ [-2^31, 2^31 - 1]` and $|a| < 2^{31} q$,
$$-2^{32} q < (-2^{31} q + 1) - (2^{31} - 1) q \le a - t q \le (2^{31} q - 1) + 2^{31} q < 2^{32} q,$$
forcing $|r| \le q - 1$. Sharpness is witnessed explicitly by $a = 2^{31} q - 2^{32}$ ($t = -2^{31}$, $r = q - 1$), while at the boundary $a = 2^{31} q$ ($t = -2^{31}$) we obtain $r = q$ exactly. By contrast, FIPS 204 Algorithm 49's unsigned $t_u \in [0, 2^{32}-1]$ maps $|a| \le 2^{31} q$ into $[-12{,}570{,}625,\ 4{,}190{,}208] \subset (-1.5q, 0.5q)$, with concrete attainment at $a = -17{,}996{,}806{,}331{,}817{,}985$ ($r_u = -12{,}570{,}625$) and $a = 17{,}996{,}806{,}323{,}437{,}568$ ($r_u = 4{,}190{,}208$). $\square$

### 1.2 Theorem 2 (`NistPQCBounds.montmul_twiddle_three_quarter_bound` — Original, with standard parametric first conjunct)
**Proof structure (`NistPQCBounds/Thm2.lean`).**
From $r \cdot 2^{32} = \zeta x - t q$ and $|t| \le 2^{31}$, we obtain the standard parametric Montgomery envelope: for every $\zeta, x, B \in \mathbb{Z}$ with $B \ge 0$ and $|x| \le B$,
$$|\mathrm{montMulDSA}(\zeta, x)| \le \left\lfloor \frac{|\zeta| B + 2^{31} q}{2^{32}} \right\rfloor.$$
Using binary modular exponentiation `powModStep` (proved equal to $b^e \bmod m$ by induction) and a depth-8 binary range checker `checkPow2`, we verify all 256 ML-DSA Montgomery twiddles $\zeta_k = (\zeta^{\mathrm{BitRev}_8(k)} \cdot 2^{32}) \bmod^{\pm} q$ ($\zeta = 1753$): all satisfy $|\zeta_k| \le 4{,}186{,}625 \le (q-1)/2 = 4{,}190{,}208$, and active NTT twiddles $k \in \{1, \dots, 255\}$ satisfy $|\zeta_k| \le 4{,}108{,}315$. Substituting $|\zeta| \le 4{,}190{,}208$ and $B = 2^{31}$ (covering the full signed `int32` range $[-2^{31}, 2^{31}-1]$) yields the sharp constant bound
$$|\mathrm{montMulDSA}(\zeta, x)| \le \left\lfloor \frac{4{,}190{,}208 \cdot 2^{31} + 2^{31} \cdot 8{,}380{,}417}{2^{32}} \right\rfloor = 6{,}285{,}312 < \frac{3}{4} q,$$
attained with equality at $\zeta = -4{,}190{,}207, x = -2^{31}$. $\square$

### 1.3 Theorem 3 (`NistPQCBounds.mldsa_forward_ntt_tight_envelope` — Original)
**Proof structure (`NistPQCBounds/Thm3.lean`).**
In the 8-layer Cooley–Tukey Forward NTT (`fwdNTTDSA`, FIPS 204 Algorithm 41 with lazy signed Montgomery multiplication and zero intermediate reductions), pass $L \in \{0, \dots, 7\}$ uses stride $\mathrm{len} = 2^{7 - L}$ and twiddle index $m = 2^L + \lfloor i / (2\,\mathrm{len}) \rfloor < 256$. By Theorem 2, if $\|f\|_\infty \le B$ entering pass $L$, then every output coefficient satisfies $\|f'\|_\infty \le B + \lfloor(4{,}186{,}625 B + 2^{31} q)/2^{32}\rfloor$. Iterating this exact recurrence across all 8 layers proves:
- Starting from $|f_j| \le q$: $\| \mathrm{NTT}(f) \|_\infty \le 42{,}082{,}245 < 5.022 q$ (**> 44% tighter** than the classical $9q = 75{,}423{,}753$ bound obtained from the `pq-crystals` Dilithium `ref/poly.c` `poly_ntt` specification comment that coefficients can grow by up to $8q$ across 8 layers [DilithiumRef]).
- Starting from ML-DSA-65/87 signing mask $|y_j| \le 2^{19}$: $\| \mathrm{NTT}(y) \|_\infty \le 34{,}164{,}644 < 4.077 q$.
- Starting from ML-DSA-44 signing mask $|y_j| \le 2^{17}$: $\| \mathrm{NTT}(y) \|_\infty \le 33{,}768{,}351 < 4.030 q$. $\square$

---

## 2. `InvNTT` Overflow Thresholds, Constant-Input Witnesses, and Sparse-Challenge Recovery (Theorems 4–6)

### 2.1 Theorem 4 (`NistPQCBounds.mldsa_invntt_critical_threshold_and_overflow_witness` — Original)
In the 8-layer unreduced Gentleman–Sande `InvNTT` (`invNTTPrefixDSA k`, denoting the state **after $k \in \{0, \dots, 8\}$ completed layers** of FIPS 204 Algorithm 42), butterfly pass $L \in \{0, \dots, 7\}$ ($\mathrm{len} = 2^L$) adds the lower half $f_i \leftarrow f_i + f_{i + \mathrm{len}}$ without reduction and applies $\mathrm{montMulDSA}(-\zeta_m, f_{i - \mathrm{len}} - f_i)$ to the upper half.

**Proof structure (`NistPQCBounds/Thm4.lean`).**
1. *Exact 2-adic Structural Invariant (Arbitrary Inputs):* For any input $f : \mathrm{Fin}\,256 \to \mathbb{Z}$ with $\|f\|_\infty \le B_{\text{crit}} = 8{,}388{,}607 = \lfloor (2^{31}-1)/256 \rfloor$, induction on the number of completed layers $k \in \{0, \dots, 8\}$ proves both `invNTTPrefixDSA_i32 k f = invNTTPrefixDSA k f` and the sharp 2-adic per-index envelope:
   $$|f^{(k)}_i| \le \begin{cases} 2^k \cdot 8{,}388{,}607 & \text{if } 2^k \mid i, \\ 2^{k - 1} \cdot 6{,}285{,}312 & \text{if } 2^k \nmid i. \end{cases}$$
   In transitioning from $k$ to $k + 1$ completed layers, partners $(i, i \pm 2^k)$ share identical divisibility by $2^k$. Hence every butterfly sum/difference stays bounded by $\max(2^{k+1} B_{\text{crit}}, 2^k \cdot 6{,}285{,}312) \le 2{,}147{,}483{,}392 \le 2^{31} - 1$, keeping `s32` strictly the identity across all 8 layers while Theorem 2 resets every upper-half entry back to $\le 6{,}285{,}312$. After $k = 8$ layers (`invNTTDSA`), only $i = 0$ satisfies $256 \mid i$, yielding $|f^{(8)}_0| \le 2{,}147{,}483{,}392$ and $|f^{(8)}_j| \le 804{,}519{,}936$ for all $j \ne 0$.
2. *Constant-Input Closed Form & Overflow Witnesses:* By induction on $k \le 8$, for any constant $c \in \mathbb{Z}$, `invNTTPrefixDSA k (fun _ => c) i = if 2^k ∣ i then 2^k * c else 0`.
   - At $c = B_{\text{crit}} + 1 = 8{,}388{,}608$: after $k \le 7$ layers (`invNTTPrefixDSA k`) all entries stay within `int32` ($\le 2^{30}$), while after 8 layers (`invNTTPrefixDSA 8 = invNTTDSA`) index `0` overflows (`exact = 2,147,483,648` vs. `int32 = -2,147,483,648`), producing nonzero modular corruption $(2^{31} - (-2^{31})) \bmod q = 2^{32} \bmod 8{,}380{,}417 = 4{,}193{,}792 \ne 0$.
   - Modeling the worst-case constant-input overflow pattern consistent with the `WOLFSSL-DILITHIUM-SMALL` defect reported in `ePrint 2026/1032`: unreduced constant inputs $c = \ell q$ stay within `int32` after 6 layers (`invNTTPrefixDSA 6`) for $\ell = 4$ (ML-DSA-44) and after 5 layers (`invNTTPrefixDSA 5`) for $\ell \in \{5, 7\}$ (ML-DSA-65/87), and strictly exceed $2^{31} - 1$ after **7 layers** (`invNTTPrefixDSA 7`, $\ell = 4$: $4{,}290{,}773{,}504$) and after **6 layers** (`invNTTPrefixDSA 6`, $\ell = 5$: $2{,}681{,}733{,}440$; $\ell = 7$: $3{,}754{,}426{,}816$). $\square$

### 2.2 Theorem 5 (`NistPQCBounds.mldsa_sparse_challenge_exact_recovery_sharp` — Mixed)
**Proof structure (`NistPQCBounds/Thm5.lean`).**
1. *Exact Integer Recovery & Sharpness:* If $q > 0$, $z \equiv y \pmod q$, $|y| \le \beta$, and $|z| < q - \beta$, then $|z - y| \le |z| + |y| < q$ with $q \mid (z - y)$, forcing $z = y$ in $\mathbb{Z}$ (hence $|z| \le \beta$). Sharpness holds for every $0 \le \beta \le q$ via $y = -\beta$, $z = q - \beta$: $z \equiv y \pmod q$, $|y| \le \beta$, $|z| = q - \beta$, yet $z \ne y$.
2. *Sparse Negacyclic Norm & Final Scaling:* In $\mathbb{Z}[X]/(X^{256} + 1)$, `negacyclicMul256 c s k` sums at most $\tau$ nonzero terms of magnitude $\le \eta$, giving $\|c \cdot s\|_\infty \le \tau \eta$. The final `InvNTT` Montgomery factor $f = 41{,}978$ satisfies $41{,}978 \cdot 256 \equiv 2^{64} \pmod q$, and Theorem 2 gives $|\mathrm{montMulDSA}(41{,}978, x)| \le 4{,}211{,}197 < 0.5026 q$ for every signed `int32` $x$. Across all six ML-DSA-44/65/87 sparse products ($c\mathbf{s}_1, c\mathbf{s}_2, c\mathbf{t}_0$, max $\tau\eta = 60 \cdot 4096 = 245{,}760$), $4{,}211{,}197 < q - \tau\eta$, certifying exact integer recovery for every signed `int32` input whose final-scaled value is congruent mod $q$ to the negacyclic product (taken as an explicit hypothesis; the NTT convolution identity is not re-proved). $\square$

### 2.3 Theorem 6 (`NistPQCBounds.mlkem_invntt_int16_layer4_overflow` — Original)
**Proof structure (`NistPQCBounds/Thm6.lean`).**
For FIPS 203 ML-KEM ($q = 3329$, $R = 2^{16}$, $q_{\text{inv}} = -3327$, twiddles $|\zeta_k| \le 1664$), signed 16-bit Montgomery multiplication maps any $|x| \le 2^{15}$ to $|\mathrm{montMulKEM}(\zeta, x)| \le 2496 < q$. In the 7-layer Gentleman–Sande `InvNTT` (`invNTTPrefixKEM k` after $k$ completed layers of FIPS 203 Algorithm 10, pass $L \in \{0, \dots, 6\}$ with $\mathrm{len} = 2^{L+1}$), induction over $k \le 3$ proves $\|f^{(k)}\|_\infty \le 2^k q \le 8q = 26{,}632 \le 32{,}767$ and exact/wrapping equivalence `invNTTPrefixKEM_i16 k f = invNTTPrefixKEM k f` for every input with $\|f\|_\infty \le q$. For the constant input $[q]^{256}$, the closed form `if 2^k ∣ (i / 2) then 2^k * q else 0` yields $26{,}632 \le 32{,}767$ after 3 layers (`invNTTPrefixKEM 3`) and exact value $16q = 53{,}264 > 32{,}767$ after 4 layers (`invNTTPrefixKEM 4`), which wraps silently in `int16` to $-12{,}272$ with nonzero modular error $(53{,}264 - (-12{,}272)) \bmod 3329 = 2{,}285 \ne 0$. Hence, for inputs with $\|f\|_\infty \le q$, mid-loop Barrett reduction is required after at most 3 layers (before completing 4 layers). $\square$

---

## 3. FIPS 204 Hint Lossless Recovery and FIPS 203 `Compress₁` Asymmetry (Theorems 7–8)

### 3.1 Theorem 7 (`NistPQCBounds.mldsa_decompose_makehint_usehint_lossless_and_sharp` — Mixed)
**Proof structure (`NistPQCBounds/Thm7.lean`).**
For any valid $(q, \gamma_2, m)$ with $\gamma_2 \ge 1, m \ge 2, q = 2 m \gamma_2 + 1$, `decompose q γ₂ r` partitions $\mathbb{Z}_q$ into $m$ contiguous cyclic buckets: bucket $0$ spans $[-\gamma_2, \gamma_2] \pmod q$ (size $2\gamma_2 + 1$, handling the wrap-around branch $r^+ - r_0 = q - 1$), while buckets $k \in \{1, \dots, m - 1\}$ span $[2k\gamma_2 - \gamma_2 + 1,\ 2k\gamma_2 + \gamma_2]$ (size $2\gamma_2$). Proving uniqueness lemmas `highBits_of_rep_zero` and `highBits_of_rep_pos` reduces $\mathrm{UseHint}(\mathrm{MakeHint}(z, r), r) = \mathrm{HighBits}(r + z)$ for all $|z| \le \gamma_2$ to clean case analysis on $r_0 > 0$ vs. $r_0 \le 0$ and whether $r_0 + z$ crosses the single adjacent bucket boundary into $(r_1 \pm 1) \bmod m$. Conversely, for every $m \ge 3$, at $r = 0$ ($(r_1, r_0) = (0, 0)$) and $z = \gamma_2 + 1$: $\mathrm{HighBits}(\gamma_2 + 1) = 1 \ne 0$, so `MakeHint = true`, and because $r_0 \le 0$, $\mathrm{UseHint} = (-1) \bmod m = m - 1 \ne 1$. Instantiating to ML-DSA-44 ($\gamma_2 = 95{,}232, m = 44$) and ML-DSA-65/87 ($\gamma_2 = 261{,}888, m = 16$) yields explicit counterexamples at $z = 95{,}233$ ($43 \ne 1$) and $z = 261{,}889$ ($15 \ne 1$). $\square$

### 3.2 Theorem 8 (`NistPQCBounds.mlkem_compress1_asymmetric_failure_threshold` — Original)
**Proof structure (`NistPQCBounds/Thm8.lean`).**
For $q = 3329$ and $0 \le z < q$, because $q$ is odd, $\lfloor (2z + 1664)/3329 \rfloor = \lfloor 2z/3329 + 1/2 \rfloor$ identically in $\mathbb{Q}$, matching FIPS 203 Eq. (4.7) round-half-up. With $\mathrm{Decompress}_1(0) = 0$ and $\mathrm{Decompress}_1(1) = 1665$, exact case splitting over $|e| \le 1664$ (including the wrap point $e = 1664$ for $m = 1$) proves:
- $m = 0$: $\mathrm{Compress}_1(0 + e) \ne 0 \iff e \ge 833 \lor e \le -833$ ($|e| \ge 833$);
- $m = 1$: $\mathrm{Compress}_1(1665 + e) \ne 1 \iff e \ge 832 \lor e \le -833$ ($e = +832 \mapsto 2497 \mapsto 0$ fails, while $e = -832 \mapsto 833 \mapsto 1$ succeeds).

Consequently, across both $m \in \{0, 1\}$, failure implies $|e| \ge 832$ and $|e| \le 831$ guarantees exact bit recovery, certifying $T = 832$ as the sharp worst-case threshold. $\square$

---

## 4. Pure-Rational Chernoff–Markov Bounds and Exact Pure-`ℚ` ML-KEM DFP Bounds (Theorems 9–10)

### 4.1 Theorem 9 (`NistPQCBounds.rational_chernoff_mgf_independent_sum` — Formalizes)
**Proof structure (`NistPQCBounds/Thm9.lean`).**
This theorem formalizes the standard exponential-moment (Chernoff–Markov) tail bound (with base $\alpha = e^t$) over finite product spaces purely in $\mathbb{Q}$ (without `Real.exp`). On any finite product probability space $\Omega = \prod_{i : \mathrm{Fin}\,n} \Omega_i$ with nonnegative rational weights $p_i : \Omega_i \to \mathbb{Q}_{\ge 0}$, integer random variables $X_i : \Omega_i \to \mathbb{Z}$, and rational base $\alpha \in \mathbb{Q}$ with $\alpha > 1$:
1. Using `zpow_sum_rat` and `Fintype.prod_sum`, $\sum_\omega (\prod_i p_i(\omega_i)) \alpha^{\sum_i X_i(\omega_i)} = \prod_i \mathbb{E}[\alpha^{X_i}]$ identically in $\mathbb{Q}$.
2. Monotonicity of $s \mapsto \alpha^s$ ($\alpha > 1$) and finite nonnegativity yield $\alpha^T \Pr[S \ge T] \le \prod_i \mathbb{E}[\alpha^{X_i}]$, hence $\Pr[S \ge T] \le \alpha^{-T} \prod_i \mathbb{E}[\alpha^{X_i}]$.
3. Applying the same bound to $-X_i$ and taking a finite set union $\{|S| \ge T\} \subseteq \{S \ge T\} \cup \{-S \ge T\}$ proves
   $$\Pr[|S| \ge T] \le \alpha^{-T}\!\left(\prod_i \mathbb{E}[\alpha^{X_i}] + \prod_i \mathbb{E}[\alpha^{-X_i}]\right).$$
4. Whenever each coordinate admits a weight-preserving sign-flipping involution $\sigma_i$, `Equiv.sum_comp` gives $\mathbb{E}[\alpha^{-X_i}] = \mathbb{E}[\alpha^{X_i}]$, collapsing the bound to $2 \alpha^{-T} \prod_i \mathbb{E}[\alpha^{X_i}]$. $\square$

### 4.2 Theorem 10 (`NistPQCBounds.mlkem_512_768_1024_certified_dfp_bounds` — Original)
**Proof structure (`NistPQCBounds/Thm10.lean`).**
Under the standard FIPS 203 / Kyber independent-summand decryption noise model (with compression errors modeled as rounding errors of independent uniform elements of $\mathbb{Z}_q$), each coefficient's decryption error is the sum of $256k$ i.i.d. Type-A terms $e_i y_i$ ($e_i, y_i \sim \mathrm{CBD}_{\eta_1}$), $256k$ i.i.d. Type-B terms $-s_i(e_{1,i} + c_{u,i})$ ($s_i \sim \mathrm{CBD}_{\eta_1}, e_{1,i} \sim \mathrm{CBD}_{\eta_2}, c_{u,i} \sim \Psi_{d_u}$), and one Type-C term $e_2 + c_v$ ($e_2 \sim \mathrm{CBD}_{\eta_2}, c_v \sim \Psi_{d_v}$), with failure threshold $T = 832$ (Theorem 8) and a 256-coefficient union bound.

To evaluate exact MGFs over $\mathrm{Fin}\,3329$ and powers up to $1024$ inside the Lean kernel in seconds without enumerating $3329$ elements or expanding 100-digit rationals, the proof combines four algebraic reductions:
1. *Closed-form $\mathrm{CBD}_\eta$ MGF:* By the binomial theorem (`add_pow`), $\mathbb{E}[\beta^{\mathrm{CBD}_\eta}] = ((\beta + 2 + \beta^{-1})/4)^\eta$.
2. *Zero-enumeration fiber histograms (`compressErrKEM_fibers_le`):* Because $x \mapsto \mathrm{Compress}_d(x)$ is injective on each error fiber $\{x \in \mathrm{Fin}\,3329 : \mathrm{compressErr}_d(x) = e\}$, every fiber has cardinality $\le 2^d$. Explicit shift injections $y \mapsto (\mathrm{Decompress}_d(y) - e) \bmod 3329$ prove exact fiber counts $|\{e=-1\}| = |\{e=0\}| = |\{e=1\}| = 1024$ and $|\{e=\pm 2\}| = 257$ for $d_u = 10$, and $|\{e=0\}| = 2048$, $|\{e=\pm 1\}| = 1281$ for $d_u = 11$. By symmetry of $s_i$ and $e_{1,i}$, Term B's MGF collapses exactly to a 3-term (resp. 2-term) rational sum.
3. *Geometric-series tail for Term C (`geom_sum_Icc_bound`):* Since $|c_v| \le B_v$ ($B_v = 104$ for $d_v = 4$; $B_v = 52$ for $d_v = 5$) and each fiber has size $\le 2^{d_v}$, telescoping $( \alpha - 1 ) \sum_{e=-B_v}^{B_v} \alpha^e = \alpha^{B_v + 1} - \alpha^{-B_v}$ bounds both $+\Psi_{d_v}$ and $-\Psi_{d_v}$ simultaneously by $(2^{d_v}/3329) \alpha^{B_v + 1} / (\alpha - 1)$, whose $\alpha^{B_v + 1}$ factor cancels algebraically against $\alpha^{-832}$ to leave $\alpha^{-(831 - B_v)}$.
4. *Symbolic-exponent scientific-notation binary squaring:* Using certified 7-significant-digit mantissa lemmas `sci_sq_le` / `sci_mul_le` / `sci_le_sq` / `sci_le_mul` keeping $10^e$ symbolic, `norm_num` certifies all three FIPS 203 parameter sets:

| Parameter Set | $(k, \eta_1, \eta_2, d_u, d_v)$ | Rational Base $\alpha$ | Certified Pure-`ℚ` DFP Bound | FIPS 203 Table 1 Ref. |
| :--- | :---: | :---: | :---: | :---: |
| **ML-KEM-512** | $(2, 3, 2, 10, 4)$ | $32/25$ | **$< 2^{-133}$** | $2^{-138.8}$ |
| **ML-KEM-768** | $(3, 2, 2, 10, 4)$ | $27/20$ | **$< 2^{-159}$** | $2^{-164.8}$ |
| **ML-KEM-1024** | $(4, 2, 2, 11, 5)$ | $27/20$ | **$< 2^{-169}$** | $2^{-174.8}$ |

Note that under the standard FIPS 203 / Kyber independent-summand noise model (compression errors modeled as rounding errors of independent uniform elements of $\mathbb{Z}_q$) with a 256-coefficient union bound, ML-KEM-512's exact pure-rational bound $< 2^{-133}$ is strictly below $2^{-128}$ without transcendental functions, floating-point arithmetic, or Gaussian approximations. $\square$

---

## 5. Scope Boundaries and Verification Summary

- **What is machine-checked:** All ten theorems in `Challenge.lean` compile with zero `sorry`, zero `admit`, zero `native_decide`, zero warnings (`lake build --wfail`), and strictly standard axioms `[propext, Classical.choice, Quot.sound]`. No theorem depends on the primality of $q$ ($8{,}380{,}417$ or $3{,}329$); every modular inverse, twiddle value, and rational inequality used is kernel-checked.
- **Explicit scope boundaries:** (i) Full algebraic ring-isomorphism correctness $\mathrm{InvNTT}(\mathrm{NTT}(f)) \equiv f \pmod q$ in $\mathbb{Z}_q[X]/(X^{256}+1)$ is outside scope (Theorems 3, 4, and 6 certify lazy-reduction signed coefficient envelopes and overflow thresholds; Theorem 5 takes the modular output congruence as an explicit hypothesis); (ii) correspondence to C/assembly source code in `pq-crystals` or `wolfSSL` is outside scope; (iii) Theorem 10 bounds decryption failure under the standard FIPS 203 / Kyber independent-summand decryption noise model (with compression errors modeled as rounding errors of independent uniform elements of $\mathbb{Z}_q$) and a 256-coefficient union bound.
- **Local multi-kernel check:** Passed `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` locally across all six independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`), reporting `Your solution is okay!` (distinct from any Palomar Registry sandboxed verification).

## Methodology & Verification

Problem formulation, theorem specification, literature alignment, and final technical review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini and Claude Code / Opus) under author direction to explore proof strategies, draft formal proofs, and cross-check edge cases. All theorems are machine-checked in Lean 4 (`v4.35.0`) with zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified against `Challenge.lean` via multi-kernel `lake comparator --paranoid`.

---

## References

- **[FIPS203]** National Institute of Standards and Technology, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*, FIPS PUB 203, August 13, 2024. `doi:10.6028/NIST.FIPS.203`.
- **[FIPS204]** National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature Standard*, FIPS PUB 204, August 13, 2024. `doi:10.6028/NIST.FIPS.204`.
- **[DilithiumRef]** CRYSTALS-Dilithium Reference Implementation (`pq-crystals/dilithium`), `ref/poly.c` (`poly_ntt` specification comment noting coefficients can grow by up to $8 \cdot Q$ across the 8 NTT layers, yielding the classical $9q$ bound for $|f_j| \le q$).
- **[LLY26]** Sunwoo Lee, Hyuk Lim, and Seunghyun Yoon, *When Removing Reductions Goes Wrong: Auditing Reduction Placement in Production ML-DSA Implementations*, IACR Cryptology ePrint Archive 2026/1032, 2026.
- **[All26]** Yacine Alloul, *Archive Certificates for ML-DSA-87 Authorizations from an Exact Bounded Relation*, IACR Cryptology ePrint Archive 2026/2739, 2026.
- **[Cam26]** Julien Cam, *An efficient Failure Probability Estimator for LWE-based encryption, and application to IBE*, IACR Cryptology ePrint Archive 2026/2751, 2026.
