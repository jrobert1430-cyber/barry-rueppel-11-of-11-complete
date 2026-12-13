# Complete Machine-Checked Resolution of All 11 Barry–Rueppel Hankel Conjectures (`arXiv:2107.00442`) & Unimodular Anti-Symplectic Hankel SSM Barrier (`DOI-74`)

[![Live Audit Site](https://img.shields.io/badge/GitHub%20Pages-Live%20Report-38bdf8?style=flat-square)](https://jrobert1430-cyber.github.io/barry-rueppel-11-of-11-complete/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20(Init--only)-4ade80?style=flat-square)](#part-1--complete-lean-4360-resolution-11--11-conjectures)
[![License: MIT](https://img.shields.io/badge/License-MIT-a78bfa?style=flat-square)](LICENSE)

**Author:** Josh Roberts (Independent Researcher, ORCID: [`0009-0005-6232-3934`](https://orcid.org/0009-0005-6232-3934))  
**Manuscript:** [`paper/main.pdf`](paper/main.pdf) ([LaTeX source](paper/main.tex)) · **Audit Sign-Off:** [`audit/BLIND_CRITIC_AUDIT.md`](audit/BLIND_CRITIC_AUDIT.md) · [`audit/MANUSCRIPT_QA_SIGNOFF.md`](audit/MANUSCRIPT_QA_SIGNOFF.md)  
**Citation:** [`CITATION.cff`](CITATION.cff) · **Zenodo Metadata:** [`.zenodo.json`](.zenodo.json) · **License:** MIT ([`LICENSE`](LICENSE))

> [!IMPORTANT]
> **Plain-English Bottom Line:** Every one of Paul Barry's **11 / 11 (100%)** numbered Rueppel/Hankel determinant conjectures from [`arXiv:2107.00442v2`](https://arxiv.org/abs/2107.00442) (plus the unnumbered Catalan mod-2 corollary in Example 9) is formally resolved in **17,951 lines** of standalone, zero-Mathlib **Lean 4.36.0** (`45` audited `#print axioms` theorems, `0` `sorry`, strictly standard axioms). Where Barry conjectured only absolute values or modulo-2 reductions, the proofs establish sharper exact signed identities over $\mathbb{Z}$ and document four preprint typos. As a downstream structural consequence (`DOI-74`), dyadic Rueppel Hankel matrices obey an exact orthogonal-symplectic identity forcing $\sigma_{Q+1} \ge 1$ for all $Q < m/2$ and tightening the rank-$Q$ linear SSM inapproximability bound at $m = 64, Q = 63$ by **4.83 × 10⁸×** (`0.1240` vs. `2.5669e-10`).

![Overview of Barry-Rueppel 11/11 Lean 4.36.0 Resolution and Dyadic Anti-Symplectic Hankel Barrier](figures/overview.svg)

Consolidated flagship repository uniting all four standalone Lean 4.36.0 proofs resolving **11 / 11 (100%)** of Paul Barry's Rueppel/Hankel determinant conjectures from `arXiv:2107.00442`, together with the self-contained **Unimodular Anti-Symplectic Hankel State-Space Model (SSM) Inapproximability Companion** ([`verify_wave_companion.py`](verify_wave_companion.py) → [`verify_wave_companion_receipt.json`](verify_wave_companion_receipt.json)).

---

## Part 1 — Complete Lean 4.36.0 Resolution (11 / 11 Conjectures)

All four modules are self-contained (`Init`-only Lean 4.36.0, zero Mathlib dependencies, zero `sorry` / `native_decide` / custom axioms). Throughout, $r(x) = \sum_{k \ge 0} x^{2^k - 1}$ (`A036987`) is the Rueppel generating function and $h_n(a) = H_{n+1}^{(0)}(a) = \det(a_{i+j})_{0 \le i,j \le n}$.

| Module | Lines | Audited Theorems | Conjectures Resolved | Key Algebraic Mechanism | Blueprint & Verifier |
| :--- | :---: | :---: | :--- | :--- | :--- |
| [`barry-rueppel-hankel/BarryRueppelHankel.lean`](barry-rueppel-hankel/BarryRueppelHankel.lean) | `3,113` | `2` | **Conj. 11** (mod 2, period 8) + Catalan mod-2 corollary | Reflected-Pascal $\mathbb{F}_2$ congruence factorization | [Blueprint](barry-rueppel-hankel/PROOF_BLUEPRINT.md) · [verify.py](barry-rueppel-hankel/verify.py) |
| [`barry-rueppel-exact-hankel/BarryRueppelExactHankel.lean`](barry-rueppel-exact-hankel/BarryRueppelExactHankel.lean) | `3,318` | `10` | **Conj. 8** (`A268411`), **Conj. 10** (period 4), **Conj. 23** (`A268411`) | Even–odd parity conjugation & exact $\mathbb{Z}$ shifts | [Blueprint](barry-rueppel-exact-hankel/PROOF_BLUEPRINT.md) · [verify.py](barry-rueppel-exact-hankel/verify.py) |
| [`barry-rueppel-runs-hankel/BarryRueppelRunsHankel.lean`](barry-rueppel-runs-hankel/BarryRueppelRunsHankel.lean) | `4,835` | `12` | **Conj. 4** (`A037834`), **Conj. 13** (`A005811`), **Conj. 15 & 16** (`A005811`) | Parity conjugation + rank-1 / top-left perturbation | [Blueprint](barry-rueppel-runs-hankel/PROOF_BLUEPRINT.md) · [verify.py](barry-rueppel-runs-hankel/verify.py) |
| [`barry-rueppel-final-trio/BarryRueppelFinalTrio.lean`](barry-rueppel-final-trio/BarryRueppelFinalTrio.lean) | `6,685` | `21` | **Conj. 17** (`A088748`), **Conj. 18** (`A014577`), **Conj. 22** (`A043545`) | Desnanot–Jacobi condensation & $\mathbb{Z}[b,c]$ Hankel ratios | [Blueprint](barry-rueppel-final-trio/PROOF_BLUEPRINT.md) · [verify.py](barry-rueppel-final-trio/verify.py) |
| **Total** | **`17,951`** | **`45`** | **11 / 11 + Catalan mod-2** | **5 unified elementary mechanisms** | [`verify_all.py`](verify_all.py) |

### Summary of Exact Proved Laws (11 / 11 Conjectures)

| Conjecture | Barry Ref (`rconj_1.tex`) | Generating Function / OEIS | Exact Proved Formula | Key Lean Theorem(s) |
| :---: | :--- | :--- | :--- | :--- |
| **Conj. 4** | L151 | $1 \pm x + x^2 r(x^2)$ (`A037834`) | $h_0 = 1$; for $n \ge 1$, $h_n = (-1)^{1 + \binom{n+1}{2} + \mathrm{runs}_1(n)} \mathrm{A037834}(n)$ | `barry_conjecture_4`, `barry_conjecture_4_signed` |
| **Conj. 8** | L177 | $(1 + x r(x))^{-1}$ (`A339422` / `A268411`) | $h_n = (-1)^{\binom{n}{2} + \mathrm{runs}_1(n)}$; $\frac{(-1)^{\binom{n}{2}} - h_n}{2} = (-1)^{\binom{n}{2}} \mathrm{A268411}(n)$ | `barry_conjecture_8_exact_general`, `barry_conjecture_8_signed`, `barry_conjecture_8_abs` |
| **Conj. 10** | L195 | $1 - x / r(x^2)$ | $h_n = 1$ ($n \equiv 0$), $-1$ ($n \equiv 1,2$), $0$ ($n \equiv 3 \pmod 4$) | `barry_conjecture_10`, `barry_conjecture_10_general` |
| **Conj. 11** | L204 (Ex. 9) | $1 - x + x^2 / r(x^2)$ (mod 2) | $h_n \bmod 2 = 0$ if $n \equiv 1, 6 \pmod 8$, else $1$ (+ Catalan mod-2) | `barry_conjecture_11`, `barry_conjecture_11_general` |
| **Conj. 13** | L216 | $x + 1 / r(x^2)$ (`A005811`) | $h_n = (-1)^{n + \binom{n+2}{2} + \mathrm{runs}_1(n+1)} \mathrm{A005811}(n+1)$ for all $n \ge 0$ | `barry_conjecture_13`, `barry_conjecture_13_signed_general` |
| **Conj. 15** | L230 | $1 - x + x^2 / (1 \pm x^2 r(x^2))$ (`A005811`) | $h_0 = 1$; for $n \ge 1$, $\|h_n^\pm\| = \mathrm{A005811}(n-1)$ with exact signed law | `barry_conjecture_15`, `barry_conjecture_15_16_signed_general` |
| **Conj. 16** | L239 | $1 \pm x + x^2 / (1 \pm x^2 r(x^2))$ (`A005811`) | Identical Hankel transform to Conj. 15 ($h_n$ depends on $\pm 1$ via $s^2 = 1$) | `barry_conjecture_16`, `barry_conjecture_15_16_signed` |
| **Conj. 17** | L256 | $1 + x r(x^2)/(1 - x^2 r(x^2))$ (`A088748`) | $h_{2n} = (-1)^n \mathrm{A088748}(n)^2$ ($n \ge 0$), $h_{2n-1} = (-1)^n$ ($n \ge 1$) | `barry_conjecture_17_even`, `barry_conjecture_17_odd`, `barrySeq17_eq_series` |
| **Conj. 18** | L274 | $r_{b,c}(x) = 1 + cx + b(x^3 + x^7 + \cdots)$ (`A014577`) | Exact $\mathbb{Z}[b,c]$ Hankel forms & 4 cleared-denominator Heilermann–Wall ratios | `H0_rbc_even`, `H0_rbc_odd`, `H1_rbc_split`, `barry_conjecture_18_bullet1..4` |
| **Conj. 22** | L377 | $H_n = h_n(1 - r)$, $h_n = h_n(\Delta r)$ (`A043545`) | $h_n^2 = (-1)^{n+1}(\|H_{n+1}\| - \|H_n\|)$ for all $n \ge 0$ | `barry_conjecture_22_exact_signed`, `barry_conjecture_22_abs` |
| **Conj. 23** | L383 | $h_n = H_{n+1}^{(0)}(r)$, $H_n = H_{n+1}^{(1)}(r)$ (`A268411`) | $(1 + (-1)^n h_n H_n)/2 = \mathrm{A268411}(n + 1)$ for all $n \ge 0$ | `rueppel_H0_exact`, `rueppel_H1_exact`, `barry_conjecture_23` |

---

## Part 2 — Companion Theorems: Unimodular Anti-Symplectic Hankel SSM Barrier

Combining unimodularity ($|\det H_m(r)| = 1$ for all $m \ge 1$) and exact Frobenius sparsity ($\|H_m(r)\|_F^2 = 2m - 1$) of the power-of-two Rueppel trigger $r_t = \mathbf{1}_{t+1 \in 2^{\mathbb{Z}_{\ge 0}}}$ with dyadic block symmetry yields two self-contained downstream theorems verified in [`verify_wave_companion.py`](verify_wave_companion.py) ([`verify_wave_companion_receipt.json`](verify_wave_companion_receipt.json)):

1. **Unimodular-Hankel Linear SSM Inapproximability Barrier:** No rank-$Q$ causal LTI recurrence / linear SSM over $\mathbb{C}$ can approximate the $O(\log m)$-sparse Rueppel trigger at horizon $m > Q$: split-spectrum AM–GM + Eckart–Young yields $\|H_m(r) - H_m(h)\|_2 \ge (Q/(2m-1))^{Q/(2(m-Q))}$ (verified at $m = 64$: analytical lower bounds `0.9352` at $Q=2$ and `0.7080` at $Q=16$ strictly under actual SVD `2.7355` and `1.5044`).
2. **Dyadic Orthogonal-Symplectic Complex Structure & 4.83 × 10⁸× Tightened Barrier:** For every dyadic horizon $m = 2^L$ and nonzero weights $a_0,\dots,a_L$, the orthogonal-symplectic complex structure (anti-involution, $\Omega_L^2 = -I_m$, with involution $X \mapsto \Omega_L^\top X \Omega_L$) $\Omega_L \in O(m) \cap Sp(m)$ obeys the exact matrix identity

   $$\Omega_L^\top H_{2^L}(a)\,\Omega_L H_{2^L}(a) + a_L^2 I_m = 0,$$

   pairing singular values reciprocally ($\sigma_k \sigma_{m+1-k} = a_L^2$) with a strict spectral gap at $a_L$ ($\det(H \pm a_L I) = (\pm 1)^{2^{L-1}} (-1)^{\mathbf{1}_{L=2}} a_{L-1}^{m/2} a_L^{m/2} \neq 0$) and exact hyperbolic energy $\operatorname{tr}(H^2) - m a_L^2 = \sum_{j=0}^{L-1} 2^j a_j^2$. Combining this pairing with a Z3 NLSAT-proved Cauchy–Schwarz Frobenius tail bound (`0` violations across $m \in \{4, 8, 16, 32, 64\}$) forces $\sigma_{Q+1} \ge 1$ for all $Q < m/2$ and tightens the $m = 64, Q = 63$ spectral lower bound by **4.83 × 10⁸×** (`483,264,215.66×`).

| Rank $Q$ ($m = 64$) | AM–GM Operator LB | Anti-Symplectic Operator LB | Actual SVD $\|H_{64}(r) - H_{64}(h)\|_2$ | AM–GM Tail $\| \cdot \|_F^2$ LB | Actual Tail $\| \cdot \|_F^2$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `Q = 2` | `0.9352` | `1.0000` | `2.7355` | `54.230` | `105.955` |
| `Q = 4` | `0.8911` | `1.0000` | `2.3937` | `47.647` | `91.510` |
| `Q = 8` | `0.8208` | `1.0000` | `1.9924` | `37.727` | `70.074` |
| `Q = 16` | `0.7080` | `1.0000` | `1.5044` | `24.063` | `41.711` |
| `Q = 63` | `2.5669e-10` | `0.1240` (`4.83 × 10⁸×` tighter) | `—` | `—` | `—` |

---

## Assumptions, Verification & How to Challenge / Reproduce

### Scope, Axioms & Documented Errata in `arXiv:2107.00442v2`

- **Lean Axiom Footprint:** All 45 `#print axioms` exports across the four standalone Lean 4.36.0 files depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]` (`barrySeq17_eq_series` uses only `[propext, Quot.sound]`). There are **zero** `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `partial` declarations in Lean code.
- **Conjecture 18 Classical Bridge:** `BarryRueppelFinalTrio.lean` formally proves the exact $\mathbb{Z}[b,c]$ Hankel determinants `H0_rbc_even`, `H0_rbc_odd`, `H1_rbc_split` (nonvanishing for $b,c \neq 0$) and all four cleared-denominator Hankel-ratio identities (`barry_conjecture_18_bullet1..4`); identifying those ratios with the unique Stieltjes continued-fraction coefficients $s_{b,c}(n)$ uses the classical Heilermann (1846) / Wall (2001) theorem external to Lean.
- **Preprint Errata Found & Resolved:**
  1. **Conjectures 4, 15, 16 ($n = 0$ base case):** $h_0 = 1$, while the signed $\mathrm{A037834}(n)$ and $\mathrm{A005811}(n-1)$ formulas hold for all $n \ge 1$.
  2. **Conjecture 11 (sign typo in Barry's Example 9 table):** Barry's displayed integer sequence belongs to $1 - x - x^2/r(x^2)$ whereas the printed formula is $1 - x + x^2/r(x^2)$; both are congruent modulo $2$ (and congruent to $1 - x \pm x^2/c(x^2)$).
  3. **Conjectures 15 & 16 (denominator sign mismatch):** Barry's Example 14 numerical expansion uses $1 - x^2 r(x^2)$ while Conjectures 15 & 16 print $1 + x^2 r(x^2)$. Lean formalizes the literal `+` denominator; [`audit/BLIND_CRITIC_AUDIT.md`](audit/BLIND_CRITIC_AUDIT.md) proves both denominator signs yield $|h_n^\pm| = \mathrm{A005811}(n-1)$ for all $n \ge 1$.
  4. **Conjecture 17 & 22 typos:** Barry's Conjecture 17 prints a duplicate `(x - x^2)` numerator factor; Conjecture 22 omits the outer absolute value in $\sqrt{\bigl||H_{n+1}| - |H_n|\bigr|}$, repaired by the exact signed identity $h_n^2 = (-1)^{n+1}(|H_{n+1}| - |H_n|)$.

### What Would Falsify These Results?

1. Any non-standard axiom, `sorry`, or forbidden token appearing outside comments in `*/*.lean`.
2. Any mismatch between the Lean formal definitions (`detInt`, `IsPowerSeriesInv`, `rueppel`, `runsOfOnes`, `a005811`, `a037834`, `a088748`, `paperfolding`) and standard mathematical / OEIS definitions.
3. Any $m \in \{4, 8, 16, 32, 64\}$ or rank $Q < m$ violating the singular-value pairing, hyperbolic energy, or Cauchy–Schwarz tail bound in [`verify_wave_companion.py`](verify_wave_companion.py).

### Reproduce Locally

Each `.lean` file is a standalone `Init`-only file (there is no `lakefile.lean`; invoke `lean` directly on each file). `verify_all.py` requires only Python 3's standard library; `verify_wave_companion.py` requires `numpy`, `sympy`, and `z3-solver`.

```bash
# 1. Zero-dependency Python verification of all 4 modules (11/11 conjectures)
python3 verify_all.py

# 2. Companion SymPy + Z3 NLSAT + SVD barrier verification (requires numpy, sympy, z3-solver)
python3 verify_wave_companion.py

# 3. Kernel-verify all four standalone Lean 4.36.0 proofs (zero Mathlib)
for f in */*.lean; do lean "$f"; done

# 4. Forbidden-token audit across all Lean sources
rg -n '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b' */*.lean
```
