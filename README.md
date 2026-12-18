# Exact Lazy-Reduction Envelopes and Machine-Checked Decryption-Failure Bounds for ML-DSA (FIPS 204) and ML-KEM (FIPS 203) (Lean 4)

A complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization establishing **ten machine-checked theorems** for the NIST post-quantum cryptographic standards **ML-DSA** ([FIPS 204](https://doi.org/10.6028/NIST.FIPS.204)) and **ML-KEM** ([FIPS 203](https://doi.org/10.6028/NIST.FIPS.203)), alongside reduction-placement auditing results by Lee, Lim, and Yoon ([ePrint 2026/1032](https://eprint.iacr.org/2026/1032)).

Every theorem is proved purely over exact integers (`ℤ`) and rationals (`ℚ`)—with **no `Real.exp`, no floating-point arithmetic, no Gaussian approximation, and no unformalized arithmetic assumptions** (no theorem depends on the primality of $q$; every modular inverse, twiddle value, and rational inequality used is kernel-checked).

Of the ten compared theorems in [`Challenge.lean`](Challenge.lean):
- **Two formalize standard or reference results**: signed `pq-crystals` vs. FIPS 204 Algorithm 49 unsigned Montgomery reduction bounds (Theorem 1), and the standard finite-distribution Chernoff–Markov MGF inequality formalized purely in `ℚ` without `Real.exp` (Theorem 9);
- **Two are mixed theorems** combining formalizations of `ePrint 2026/1032` and FIPS 204 Algorithms 36–40 with original sharp boundary counterexamples and `int32` scaling bounds (Theorems 5 and 7);
- **Six are original theorems** (Theorems 2, 3, 4, 6, 8, and 10: the sharp `< 3/4 q` twiddle-product bound `6,285,312` across all signed `int32` and its attainment witness, paired with the standard parametric Montgomery envelope in Theorem 2; a 44%-tightened ML-DSA Forward NTT envelope; the exact ML-DSA `InvNTT` critical threshold `B_crit = 8,388,607`, wrap witness, and constant-input overflow pattern consistent with `ePrint 2026/1032`; ML-KEM `int16` `InvNTT` safety after 3 layers and overflow after 4 layers for `‖f‖∞ ≤ q`; exact sign-asymmetric `Compress₁` failure characterization; and exact pure-`ℚ` decryption failure bounds for ML-KEM-512, 768, and 1024 under the standard FIPS 203 / Kyber independent-summand noise model).

## Summary of Compared Theorems

| # | Lean Declaration (`Solution.lean`) | Provenance | Formalized Statement |
|---|---|---|---|
| 1 | `NistPQCBounds.montgomery_reduce_dsa_exact_bounds` | **Formalizes** FIPS 204 Alg. 49 & `pq-crystals` | For $q = 8{,}380{,}417$, $R = 2^{32}$, $q_{\text{inv}} = 58{,}728{,}449$ ($q \cdot q_{\text{inv}} \equiv 1 \pmod{2^{32}}$): proves exact congruence $r \cdot 2^{32} \equiv a \pmod q$, sharp bound $|a| < 2^{31}q \implies |r| \le q - 1$ with attainment at $a = 2^{31}q - 2^{32}$, exact boundary $r = q$ at $a = 2^{31}q$, and contrasts FIPS 204 Alg. 49 unsigned reduction range $[-12{,}570{,}625,\ 4{,}190{,}208] \subset (-1.5q, 0.5q)$ with concrete attainment witnesses. |
| 2 | `NistPQCBounds.montmul_twiddle_three_quarter_bound` | **Mixed** (standard parametric envelope + `< 3/4 q` bound; priority unknown where unresolved) | Proves the standard parametric envelope $|\mathrm{montmul}(\zeta, x)| \le (|\zeta| B + 2^{31} q)/2^{32}$ for $|x| \le B$; verifies all 256 ML-DSA Montgomery twiddles satisfy $|\zeta_k| \le 4{,}186{,}625$ ($\le 4{,}108{,}315$ for $k \in 1..255$); and proves the original sharp bound $|\mathrm{montmul}(\zeta, x)| \le 6{,}285{,}312 < \frac{3}{4} q$ for every signed `int32` $x \in [-2^{31}, 2^{31}-1]$ and $|\zeta| \le (q-1)/2 = 4{,}190{,}208$, attained at $\zeta = -4{,}190{,}207, x = -2^{31}$. |
| 3 | `NistPQCBounds.mldsa_forward_ntt_tight_envelope` | **New bound/model** (priority vs. literature unknown where unresolved) | Formalizes the exact 8-layer Cooley–Tukey ML-DSA Forward NTT with zero intermediate reductions: starting from $|f_j| \le q$, proves $\|\mathrm{NTT}(f)\|_\infty \le 42{,}082{,}245 < 5.022 q$ (**> 44% tighter** than the classical $9q$ bound from the `pq-crystals` Dilithium `poly_ntt` comment); for signing masks $|y_j| \le 2^{19}$ (ML-DSA-65/87) and $|y_j| \le 2^{17}$ (ML-DSA-44), proves $\|\mathrm{NTT}(y)\|_\infty \le 34{,}164{,}644 < 4.077 q$ and $\le 33{,}768{,}351 < 4.030 q$. |
| 4 | `NistPQCBounds.mldsa_invntt_critical_threshold_and_overflow_witness` | **Original** (models overflow pattern from `ePrint 2026/1032`) | Formalizes the 8-layer unreduced Gentleman–Sande ML-DSA `InvNTT` (exact and wrapping `int32`): proves every arbitrary input with $|f_j| \le B_{\text{crit}} = 8{,}388{,}607 = \lfloor(2^{31}-1)/256\rfloor$ stays strictly inside `int32` after every $k \le 8$ layers (`invNTTDSA_i32 = invNTTDSA`, $|f_{\text{out}}[0]| \le 2{,}147{,}483{,}392$, and $|f_{\text{out}}[j]| \le 804{,}519{,}936$ for $j \ne 0$); proves `[8388608]*256` wraps to $-2^{31}$ at index `0` after 8 layers with nonzero modular corruption $2^{32} \bmod q = 4{,}193{,}792$; and models the worst-case constant-input overflow pattern consistent with the `WOLFSSL-DILITHIUM-SMALL` defect reported in `ePrint 2026/1032`, proving unreduced $[\ell q]^{256}$ stays within `int32` after 6 layers ($\ell = 4$) and 5 layers ($\ell = 5, 7$) and strictly overflows `int32` after 7 layers ($\ell = 4$) and after 6 layers ($\ell = 5, 7$). |
| 5 | `NistPQCBounds.mldsa_sparse_challenge_exact_recovery_sharp` | **Mixed** (formalizes `ePrint 2026/1032` + **Original** sharp boundary) | Proves sharp exact-integer recovery ($z \equiv y \pmod q$, $|y| \le \beta$, $|z| < q - \beta \implies z = y \land |z| \le \beta$) and explicit failure witness at $|z| = q - \beta$; proves the exact negacyclic $\mathbb{Z}[X]/(X^{256}+1)$ bound $\|c \cdot s\|_\infty \le \tau \cdot \eta$; proves final `InvNTT` Montgomery scaling by $f = 41{,}978$ maps every signed `int32` into $[-4{,}211{,}197, 4{,}211{,}197]$ ($< 0.5026 q$); and certifies exact integer recovery for $c\mathbf{s}_1, c\mathbf{s}_2, c\mathbf{t}_0$ across ML-DSA-44, 65, and 87 for every signed `int32` input whose final-scaled value is congruent mod $q$ to the negacyclic product (explicit hypothesis; the NTT convolution identity is not re-proved). |
| 6 | `NistPQCBounds.mlkem_invntt_int16_layer4_overflow` | **New bound/model** (priority vs. literature unknown where unresolved) | Formalizes the 7-layer FIPS 203 ML-KEM Gentleman–Sande `InvNTT` ($q = 3329$, signed `int16`): proves universal `int16` safety and exact/wrapping equivalence after $k \le 3$ layers ($\le 8q = 26{,}632 \le 32{,}767$) for all inputs with $\|f\|_\infty \le q$, and strict `int16` overflow after 4 layers on `[q]*256` ($16q = 53{,}264$ wrapping to $-12{,}272$ with nonzero modular error $2{,}285 \bmod 3329$), showing that for inputs with $\|f\|_\infty \le q$, mid-loop Barrett reduction is required after at most 3 layers (before completing 4 layers). |
| 7 | `NistPQCBounds.mldsa_decompose_makehint_usehint_lossless_and_sharp` | **Mixed** (formalizes FIPS 204 Algs. 36–40 + **Original** counterexamples) | Formalizes exact FIPS 204 `Decompose`, `HighBits`, `LowBits`, `MakeHint`, and `UseHint` for all valid $(q, \gamma_2, m)$ with $q = 2m\gamma_2 + 1$, $\gamma_2 \ge 1, m \ge 2$: proves exact reconstruction and lossless recovery $\mathrm{UseHint}(\mathrm{MakeHint}(z, r), r) = \mathrm{HighBits}(r + z)$ for all $r \in \mathbb{Z}$ and $|z| \le \gamma_2$, paired with sharp boundary failure witnesses at $r = 0, z = \gamma_2 + 1$ for all $m \ge 3$ (`95233` $\to 43 \ne 1$ for ML-DSA-44; `261889` $\to 15 \ne 1$ for ML-DSA-65/87). |
| 8 | `NistPQCBounds.mlkem_compress1_asymmetric_failure_threshold` | **New bound/model** (priority vs. literature unknown where unresolved) | For FIPS 203 $q = 3329$, proves `Compress₁` equivalence to rational round-half-up and characterizes exact decryption failure for $|e| \le 1664$: $m = 0$ fails iff $e \ge 833 \lor e \le -833$ ($|e| \ge 833$), whereas $m = 1$ fails iff $e \ge 832 \lor e \le -833$ ($e = +832$ fails while $e = -832$ succeeds!), certifying the exact worst-case threshold $T = 832$. |
| 9 | `NistPQCBounds.rational_chernoff_mgf_independent_sum` | **Formalizes** (standard Chernoff bound; pure-`ℚ`, `Real.exp`-free Lean formalization) | Formalizes the standard exponential-moment (Chernoff–Markov) tail bound over finite product spaces purely in `ℚ` (no `Real.exp`): for any finite independent integer-valued discrete distributions and rational base $\alpha > 1$, proves exact MGF factorization, upper tail, two-sided tail $\Pr[|S| \ge T] \le \alpha^{-T}(\prod_i \mathbb{E}[\alpha^{X_i}] + \prod_i \mathbb{E}[\alpha^{-X_i}])$, and involution-symmetric corollary $\le 2\alpha^{-T}\prod_i \mathbb{E}[\alpha^{X_i}]$. |
| 10 | `NistPQCBounds.mlkem_512_768_1024_certified_dfp_bounds` | **New bound/model** (priority vs. literature unknown where unresolved) | Instantiates Theorem 9 on the exact FIPS 203 discrete distributions ($\mathrm{CBD}_{\eta_1}, \mathrm{CBD}_{\eta_2}$ and uniform rounding errors $\Psi_{d_u}, \Psi_{d_v}$) at $T = 832$ ($\alpha = 32/25$ for ML-KEM-512; $\alpha = 27/20$ for ML-KEM-768 and 1024), certifying exact pure-`ℚ` (no floating-point, no Gaussian approximation) DFP bounds under the standard FIPS 203 / Kyber independent-summand noise model (compression errors modeled as rounding errors of independent uniform elements of $\mathbb{Z}_q$) with a 256-coefficient union bound: **ML-KEM-512 $< 2^{-133}$**, **ML-KEM-768 $< 2^{-159}$**, and **ML-KEM-1024 $< 2^{-169}$**. |

## Repository Structure

- [`Challenge.lean`](Challenge.lean) — Self-contained Mathlib-only specification (286 lines, 18.8 KiB, zero custom `structure`/`inductive`/`class` declarations) stating all ten theorems.
- [`Solution.lean`](Solution.lean) — Top-level entry point exporting complete proofs of all ten theorems with zero placeholders.
- `NistPQCBounds/`:
  - [`Defs.lean`](NistPQCBounds/Defs.lean) — Core definitions mirrored verbatim from `Challenge.lean`.
  - [`Thm1.lean`](NistPQCBounds/Thm1.lean) — Signed vs. unsigned ML-DSA Montgomery reduction bounds.
  - [`Thm2.lean`](NistPQCBounds/Thm2.lean) — Standard parametric Montgomery envelope, 256-twiddle verification, and sharp `< 3/4 q` bound.
  - [`Thm3.lean`](NistPQCBounds/Thm3.lean) — 8-layer ML-DSA Forward NTT minimax envelope (`< 5.022 q`) and signing-mask bounds.
  - [`Thm4.lean`](NistPQCBounds/Thm4.lean) — ML-DSA `InvNTT` critical threshold (`8,388,607`), wrap witness, and constant-input overflow witnesses after 6/7 layers.
  - [`Thm5.lean`](NistPQCBounds/Thm5.lean) — Exact-integer recovery sharp boundary, negacyclic sparse norm, and final scaling (`41,978`) under modular congruence.
  - [`Thm6.lean`](NistPQCBounds/Thm6.lean) — ML-KEM `int16` `InvNTT` safety after 3 layers (`‖f‖∞ ≤ q`) and overflow witness after 4 layers.
  - [`Thm7.lean`](NistPQCBounds/Thm7.lean) — FIPS 204 `Decompose`/`MakeHint`/`UseHint` lossless recovery and `|z| = γ₂ + 1` counterexamples.
  - [`Thm8.lean`](NistPQCBounds/Thm8.lean) — FIPS 203 `Compress₁` rational equivalence and exact sign-asymmetric failure characterization.
  - [`Thm9.lean`](NistPQCBounds/Thm9.lean) — Pure-`ℚ` (`Real.exp`-free) Lean formalization of the finite-distribution Chernoff–Markov MGF bound.
  - [`Thm10.lean`](NistPQCBounds/Thm10.lean) — Algebraic compression-error histograms, geometric-series tails, symbolic-exponent binary squaring, and ML-KEM-512/768/1024 DFP bounds.
- [`PAPER.md`](PAPER.md) — Mathematical write-up of all ten proofs, subtle edge-case findings, scope boundaries, and references.
- [`comparator.json`](comparator.json) & [`formalization.yaml`](formalization.yaml) — Palomar verification and v0.4 metadata manifests.
- [`CITATION.cff`](CITATION.cff) & [`.zenodo.json`](.zenodo.json) — Citation and archival metadata.

## Local Verification

Requirements: Lean 4 `v4.35.0` (installed via `elan`).

```bash
# 1. Fetch prebuilt Mathlib oleans and build all targets
lake exe cache get
lake build --wfail

# 2. Local multi-kernel Comparator pre-check
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```

All ten compared declarations compile cleanly under Lean `v4.35.0` (`lake build --wfail` exits 0 with 0 errors and 0 warnings), depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]` (`#print axioms`), contain 0 `sorry`, 0 `admit`, and 0 `native_decide` outside `Challenge.lean`, and passed a local pre-submission check with `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` across all six independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and `Lean default`), printing `Your solution is okay!` (separate from any Palomar Registry sandboxed run).

## Methodology & Verification

Problem formulation, theorem specification, literature alignment, and final technical review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini and Claude Code / Opus) under author direction to explore proof strategies, draft formal proofs, and cross-check edge cases. All theorems are machine-checked in Lean 4 (`v4.35.0`) with zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified against `Challenge.lean` via multi-kernel `lake comparator --paranoid`.

## License

Licensed under the Apache License 2.0 ([LICENSE](LICENSE)).
