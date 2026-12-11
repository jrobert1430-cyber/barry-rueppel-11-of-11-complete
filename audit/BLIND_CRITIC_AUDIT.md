# Alpöge B.6 Adversarial Blind Critic Audit — DOI-74 (`barry-rueppel-11-of-11-complete`)

**Audit Date:** 2026-12-11  
**Auditor Role:** Independent Adversarial Blind Critic (read-only over all source files)  
**Target Repository:** [`/home/jrob1/projects/barry-rueppel-11-of-11-complete/`](file:///home/jrob1/projects/barry-rueppel-11-of-11-complete/)  
**Primary Source Verified Against:** Paul Barry, *"Conjectures and results on some generalized Rueppel sequences"*, `arXiv:2107.00442v2` `[math.CO]` (submitted 2021-07-01, v2 2021-07-04; unpublished arXiv preprint; verbatim TeX source `rconj_1.tex`, 484 lines, inspected directly).  
**Target Venue:** *Journal of Combinatorial Theory, Series A (JCTA)*.

---

## 1. Executive Verdict

- **Verdict:** **`SIGN-OFF`** *(All 11/11 numbered conjectures of `arXiv:2107.00442` are mathematically resolved with exact closed forms, and all 4 standalone `Init`-only Lean 4.36.0 proofs pass fresh kernel verification with zero `sorry`, zero `native_decide`, and strictly standard axioms. JCTA manuscript drafting MUST incorporate the 5 P1 precision/errata/scope guardrails in Section 6.)*
- **`first_unjustified_step`:** `"none — all 11/11 Lean proofs and algebraic companion identities verified; Conjecture 18 relies transparently on the classical Heilermann–Wall S-fraction Hankel-ratio theorem (external to Lean)"`
- **P0 Blockers:** `0`
- **P1 Manuscript / Scope / Errata Guardrails:** `5`
- **P2 Minor Hygiene / Citation Items:** `4`

---

## 2. Fresh Kernel & Independent Verifier Receipts

All verification checks were executed freshly on 2026-12-11 (without modifying any repository file):

| Check | Exact Command | Exit Code | Wall Time | Key Output / Axioms |
| :--- | :--- | :---: | :---: | :--- |
| **Lean 4.36.0 — Conj 11** | `timeout 180s env ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean barry-rueppel-hankel/BarryRueppelHankel.lean` | `0` | `5.24s` | `3,113` lines; `0` errors/warnings; `barry_conjecture_11`, `barry_conjecture_11_general` $\subseteq$ `[propext, Classical.choice, Quot.sound]`. |
| **Lean 4.36.0 — Conj 8, 10, 23** | `timeout 180s env ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean barry-rueppel-exact-hankel/BarryRueppelExactHankel.lean` | `0` | `11.20s` | `3,318` lines; `0` errors/warnings; all 10 `#print axioms` exports $\subseteq$ `[propext, Classical.choice, Quot.sound]`. |
| **Lean 4.36.0 — Conj 4, 13, 15, 16** | `timeout 180s env ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean barry-rueppel-runs-hankel/BarryRueppelRunsHankel.lean` | `0` | `21.45s` | `4,835` lines; `0` errors/warnings; all 12 `#print axioms` exports $\subseteq$ `[propext, Classical.choice, Quot.sound]`. |
| **Lean 4.36.0 — Conj 17, 18, 22** | `timeout 180s env ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean barry-rueppel-final-trio/BarryRueppelFinalTrio.lean` | `0` | `24.37s` | `6,685` lines; `0` errors/warnings; all 21 `#print axioms` exports $\subseteq$ `[propext, Classical.choice, Quot.sound]` (`barrySeq17_eq_series` uses only `[propext, Quot.sound]`). |
| **Forbidden Token Scan** | `rg -n '\b(sorry\|admit\|axiom\|native_decide\|unsafe\|implemented_by\|extern\|partial)\b' */*.lean` | `0` | `<0.1s` | Only 2 comment-header hits (`BarryRueppelRunsHankel.lean:6`, `BarryRueppelFinalTrio.lean:4`); **zero** occurrences in code. |
| **Python Suite (`verify_all.py`)** | `python3 verify_all.py` | `0` | `65.42s` | `[PASS]` all 4 zero-dependency sub-verifiers (`barry-rueppel-hankel`, `exact-hankel`, `runs-hankel`, `final-trio`). |
| **Wave Companion (`verify_wave_companion.py`)** | `micro-frontier-lab/.venv/bin/python verify_wave_companion.py` | `0` | `0.65s` | `all_passed=True`; SymPy exact $m=1..16$ + dyadic $L=1..3$, Z3 NLSAT `unsat`, SVD $m \in \{4,8,16,32,64\}$ (`0` violations, $4.83\times 10^8\times$ ratio at $m=64, Q=63$). *(Note: fails under bare system `python3` due to missing `numpy`/`sympy`/`z3` — see P2-1.)* |
| **Independent Audit Script** | Custom SymPy + Viskovatov S-fraction + exact-$\mathbb{Z}$ check ($n = 0..11$ / $0..23$ / $1..199$) | `0` | `~22s` | Independently verified every single one of the 11 conjectures, direct Viskovatov S-fraction extraction for $s_{b,c}(0..23)$, both denominators of Conj 15/16, and Barry's errata on Conj 11, 15/16, 17, 22. |

**Combined Lean Corpus:** `17,951` lines of pure `Init`-only Lean 4.36.0 (zero Mathlib), fresh compile time `62.26s`, **45** audited top-level theorems, **0** non-standard axioms.

---

## 3. Complete 11/11 Conjecture-by-Conjecture Mapping vs. `arXiv:2107.00442v2`

In `rconj_1.tex`, all numbered environments (`theorem`, `lemma`, `proposition`, `corollary`, `conjecture`, `definition`, `example`) share a single counter (`\newtheorem{conjecture}[theorem]{Conjecture}`). Direct inspection of the TeX source confirms there are **exactly 11 numbered conjectures**: **Conjectures 4, 8, 10, 11, 13, 15, 16, 17, 18, 22, and 23** (interleaved with Examples 1, 2, 3, 5, 7, 9, 12, 14, 21 and Propositions 6, 19, 20), plus **one unnumbered prose conjecture** inside Example 9 (L198–201, Catalan mod-2 analogue of Conjecture 11, which follows immediately from Conjecture 11 since $C_n \equiv r_n \pmod 2$).

**Indexing Dictionary:** Throughout Barry (`arXiv:2107.00442`), the Hankel transform of $(a_k)_{k \ge 0}$ is $h_n(a) = \det(a_{i+j})_{0 \le i,j \le n}$ (size $(n+1) \times (n+1)$, $n \ge 0$). Throughout the Lean modules, `hankelDet a s m` denotes the $m \times m$ shift-$s$ Hankel determinant $H_m^{(s)}(a) = \det(a_{i+j+s})_{0 \le i,j < m}$, so $h_n(a) = H_{n+1}^{(0)}(a)$ (`hankelDet a 0 (n + 1)`), and in `BarryRueppelHankel.lean`, `hankelTransform a n = detInt (hankelMat a n)` has size `Fin (n + 1)`. Let $r(x) = \sum_{k \ge 0} x^{2^k-1}$ (`A036987`), $\mathrm{runs}_1(n)$ = number of maximal blocks of `1`s in binary $n$, $\mathrm{A268411}(n) = \mathrm{runs}_1(n) \bmod 2$, $\mathrm{A005811}(n)$ = total binary runs ($\mathrm{A005811}(0)=0$), $\mathrm{A037834}(n) = \max(0, \mathrm{A005811}(n)-1)$ = binary bit transitions, $\mathrm{A088748}(n) = 1 + \mathrm{A005811}(n)$, and $P(n) = \mathrm{A014577}(n)$ = regular paperfolding sequence (`1,1,0,1,1,0,0,1,...`).

| # | Barry Ref (`rconj_1.tex`) | Generating Function / Sequence & OEIS | Exact Proved Formula (Over $\mathbb{Z}$ / $\mathbb{F}_2$) | Lean Theorem(s) & File | Independent Small-$n$ Check ($n = 0..11$) | Equivalence Status |
| :-: | :--- | :--- | :--- | :--- | :--- | :--- |
| **1** | **Conj 4** (L151) | $1 - x + x^2 r(x^2)$ (and $1 + x + x^2 r(x^2)$); `A037834` | $h_0 = 1$; $\forall n \ge 1$, $h_n = (-1)^{1 + \binom{n+1}{2} + \mathrm{runs}_1(n)} \mathrm{A037834}(n)$, hence $\|h_n\| = \mathrm{A037834}(n)$. | `barry_conjecture_4`, `barry_conjecture_4_signed`, `barry_conjecture_4_zero` (`BarryRueppelRunsHankel.lean`) | `1, 0, -1, 0, 1, 2, -1, 0, 1, 2, 3, -2` (exact match to Barry L150) | **EXACT & SHARPER** *(note $n=0$ exception: $h_0 = 1 \ne 0 = \mathrm{A037834}(0)$; Lean splits `n=0` vs `1 ≤ n` honestly).* |
| **2** | **Conj 8** (L177) | $A_8(x) = \frac{1}{1 + x r(x)}$ (`A339422`); `A268411` | $\forall n \ge 0$, $h_n = (-1)^{\binom{n}{2} + \mathrm{runs}_1(n)}$; $\frac{(-1)^{\binom{n}{2}} - h_n}{2} = (-1)^{\binom{n}{2}}\mathrm{A268411}(n)$; $\left\|\frac{(-1)^{\binom{n}{2}} - h_n}{2}\right\| = \mathrm{A268411}(n)$. | `barry_conjecture_8_exact`, `barry_conjecture_8_exact_general`, `barry_conjecture_8_signed`, `barry_conjecture_8_abs` (`BarryRueppelExactHankel.lean`) | $h_n$: `1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1`; signed: `0, 1, -1, -1, 1, 0, -1, -1, 1, 0, 0, 0` (exact match to Barry L176, L183) | **EXACT & SHARPER** *(proves exact signed law for all $n \ge 0$; also refutes Barry's informal `A043725` sign-change remark in L184).* |
| **3** | **Conj 10** (L195) | $A_{10}(x) = 1 - \frac{x}{r(x^2)}$ | $\forall n \ge 0$, $h_n = 1$ ($n \equiv 0$), $-1$ ($n \equiv 1, 2$), $0$ ($n \equiv 3 \bmod 4$). | `barry_conjecture_10`, `barry_conjecture_10_general` (`BarryRueppelExactHankel.lean`) | `1, -1, -1, 0, 1, -1, -1, 0, 1, -1, -1, 0` (exact match to Barry L193) | **EXACT** *(all $n \ge 0$, exact $\mathbb{Z}$).* |
| **4** | **Conj 11** (L204) | $A_{11}(x) = 1 - x + \frac{x^2}{r(x^2)}$ (mod 2) | $\forall n \ge 0$, $h_n \bmod 2 = 0$ if $n \equiv 1, 6 \pmod 8$, else $1$, i.e. $\overline{1,0,1,1,1,1,0,1}$. | `barry_conjecture_11`, `barry_conjecture_11_general` (`BarryRueppelHankel.lean`) | Literal $+$: `1, 0, -1, 1, -1, -1, 0, 1, -1, 0, 1, -1`; Barry L203 ($-$): `1, -2, -1, 1, 1, 1, -2, 1, 1, 2, 1, -1`; both $\bmod 2$: `1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1` | **EXACT + COROLLARY** *(see P1-2: Barry's L203 integers are for $1-x-x^2/r(x^2)$, congruent mod 2 to literal $1-x+x^2/r(x^2)$ and to Catalan $1-x\pm x^2/c(x^2)$).* |
| **5** | **Conj 13** (L216) | $A_{13}(x) = x + \frac{1}{r(x^2)}$; `A005811` | $\forall n \ge 0$, $h_n = (-1)^{n + \binom{n+2}{2} + \mathrm{runs}_1(n+1)} \mathrm{A005811}(n+1)$, hence $\|h_n\| = \mathrm{A005811}(n+1)$. | `barry_conjecture_13`, `barry_conjecture_13_signed`, `barry_conjecture_13_signed_general` (`BarryRueppelRunsHankel.lean`) | `1, -2, -1, 2, -3, -2, -1, 2, -3, 4, 3, 2` (exact match to Barry L212) | **EXACT & SHARPER** *(all $n \ge 0$, exact signed law).* |
| **6** | **Conj 15** (L230) | $1 - x + \frac{x^2}{1 + x^2 r(x^2)}$ (and denom $1 - x^2 r(x^2)$); `A005811` | $h_0 = 1$; $\forall n \ge 1$, $h_n^+ = (-1)^{1 + n + \binom{n}{2} + \mathrm{runs}_1(n-1)} \mathrm{A005811}(n-1)$ (and $h_n^- = (-1)^n h_n^+$), hence $\|h_n^\pm\| = \mathrm{A005811}(n-1)$. | `barry_conjecture_15`, `barry_conjecture_15_16_signed`, `barry_conjecture_15_16_signed_general`, `barry_conjecture_15_16_zero` (`BarryRueppelRunsHankel.lean`) | Denom $+$: `1, 0, -1, 2, 1, -2, 3, 2, 1, -2, 3, -4`; Denom $-$ (Barry L228): `1, 0, -1, -2, 1, 2, 3, -2, 1, 2, 3, 4` | **EXACT ON LITERAL TEXT; SEE P1-1** *(Barry's L226/L228 use denom $1-x^2 r(x^2)$ while L230/L239 print $1+x^2 r(x^2)$; BOTH hold with $\|h_n\|=\mathrm{A005811}(n-1)$ for $n\ge 1$!)* |
| **7** | **Conj 16** (L239) | $1 \pm x + \frac{x^2}{1 + x^2 r(x^2)}$ (and denom $1 - x^2 r(x^2)$); `A005811` | Identical to Conj 15: $h_n$ depends on $s = \pm 1$ only via $s^2 = 1$, so $+x$ and $-x$ have identical Hankel transforms for all $n \ge 0$. | `barry_conjecture_16`, `barry_conjecture_15_16_signed` (for arbitrary `sgn` with `sgn * sgn = 1`) (`BarryRueppelRunsHankel.lean`) | Identical to Conj 15 for both $+x$ and $-x$. | **EXACT ON LITERAL TEXT; SEE P1-1** *(exact signed law, $n \ge 1$ with $h_0 = 1$).* |
| **8** | **Conj 17** (L256) | $A_{17}(x) = 1 + \frac{x r(x^2)}{1 - x^2 r(x^2)} = \frac{1 + (x - x^2) r(x^2)}{1 - x^2 r(x^2)}$; `A088748` | $\forall n \ge 0$, $h_{2n} = (-1)^n \mathrm{A088748}(n)^2$ ($\mathrm{A088748}(n) = 1 + \mathrm{A005811}(n)$), and $\forall n \ge 1$, $h_{2n-1} = (-1)^n$; hence $\sqrt{\|h_{2n}\|} = \mathrm{A088748}(n)$. | `barry_conjecture_17_abs`, `barry_conjecture_17_even`, `barry_conjecture_17_odd`, `barry_conjecture_17_even_general`, `barry_conjecture_17_odd_general`, `barrySeq17_eq_series`, `a088748_eq_one_add_a005811` (`BarryRueppelFinalTrio.lean`) | $h_0..h_{13}$: `1, -1, -4, 1, 9, -1, -4, 1, 9, -1, -16, 1, 9, -1` (exact match to Barry L253) | **EXACT WITH BARRY TYPO CORRECTED** *(see P1-3: Barry's L252/L256 had a duplicate `(x-x^2)` factor in the numerator).* |
| **9** | **Conj 18** (L274) | $r_{b,c}(x) = 1 + cx + b(x^3 + x^7 + \cdots)$; Stieltjes parameters $s_{b,c}(n)$; `A014577` | Exact $H_m^{(0)}(r_{b,c}), H_m^{(1)}(r_{b,c})$ over $\mathbb{Z}[b,c]$ (all nonzero for $b,c \ne 0$) + cleared-denominator Heilermann–Wall identities yielding $s(8n)=s(8n+5)=c$, $s(8n+1)=s(8n+4)=-c$, $s(8n+3)=-s(8n+2)=(-1)^n b/c^2$, $s(8n+7)=-s(8n+6)=(2P(n)-1)/b$. | `H0_rbc_even`, `H0_rbc_odd`, `H1_rbc_split`, `rueppel_H1_paperfolding`, `barry_conjecture_18_bullet1`..`4` (`BarryRueppelFinalTrio.lean`) | Direct Viskovatov S-fraction extraction matches all 24 terms $s(0..23)$ and Heilermann–Wall ratios 22/22 identically! | **EXACT (WITH CLASSICAL BRIDGE)** *(see P1-4: Lean proves all exact Hankel closed forms & cleared-denominator ratios; S-fraction bridge is classical Heilermann–Wall).* |
| **10** | **Conj 22** (L377) | $H_n = h_n(1 - r)$, $h_n = h_n(\Delta r)$ where $(\Delta r)_k = r_{k+1} - r_k$; `A043545` | $\forall n \ge 0$, $h_n^2 = (-1)^{n+1}\bigl(\|H_{n+1}\| - \|H_n\|\bigr)$, hence $\|h_n\| = \sqrt{\bigl\|\|H_{n+1}\| - \|H_n\|\bigr\|}$. | `desnanot_jacobi_general`, `desnanot_jacobi_hankel`, `S_T_rueppel_pos`, `rueppel_one_sub_sign`, `barry_conjecture_22_exact_signed`, `barry_conjecture_22_abs` (`BarryRueppelFinalTrio.lean`) | $H_{0..12}$: `0, 0, -1, 0, 4, 3, -4, 0, 9, 8, -8, -7, 8`; $h_{0..11}$: `0, -1, 1, 2, 1, -1, 2, 3, 1, 0, -1, 1`; $\|H_{n+1}\|-\|H_n\|$: `0, 1, -1, 4, -1, 1, -4, 9, -1, 0, -1, 1` | **EXACT & CORRECTED SIGN LAW** *(see P1-3: Barry's L378 omits outer absolute value, giving $\sqrt{-1}$ at $n=2,4,6,\dots$).* |
| **11** | **Conj 23** (L383) | $h_n = H_{n+1}^{(0)}(r)$, $H_n = H_{n+1}^{(1)}(r)$; `A268411` | $\forall n \ge 0$, $\frac{1 + (-1)^n h_n H_n}{2} = \mathrm{A268411}(n + 1)$. | `rueppel_H0_exact`, `rueppel_H1_exact`, `barry_conjecture_23` (`BarryRueppelExactHankel.lean`) | `1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1` (exact match to $\mathrm{A268411}(n+1)$ for $n=0..11$) | **EXACT** *(all $n \ge 0$, exact $\mathbb{Z}$).* |

---

## 4. Definition Hygiene & Non-Vacuity Audit (All 4 Lean Files)

Every core mathematical definition was inspected directly in the `.lean` source to rule out circularity, tautological encodings, `Nat` subtraction underflow, or degenerate base cases:

1. **Exact $\mathbb{Z}$ Leibniz Determinant (`detInt`, `Perm`, `allPerms`, `invCount`, `permSign`):**
   - `Perm n` is an explicit bijection structure (`toFun`, `invFun`, `left_inv`, `right_inv`) on `Fin n` with extensionality `Perm.ext`.
   - `allPerms n` recursively builds the complete duplicate-free list of all $n!$ permutations (`allPerms_complete`, `allPerms_nodup`).
   - `invCount σ` counts pairs $0 \le i < j < n$ with $\sigma(j) < \sigma(i)$, and `permSign σ` is proved to be a group homomorphism (`permSign_comp`, `permSign_symm`).
   - `detInt M` sums `permSign σ * ∏_i M(i, σ(i))` over `allPerms n`. Completely standard and non-circular.
2. **Formal Power Series Inverses (`IsPowerSeriesInv`, `cauchyProd`, `seriesInv`):**
   - `IsPowerSeriesInv g f` requires `g 0 = 1` and exact Cauchy product $\sum_{r=0}^n g_r f_{n-r} = \delta_{n,0}$ for all $n \in \mathbb{N}$, with uniqueness proved (`IsPowerSeriesInv.unique`, `rueppelSqInv_unique`).
   - All power-series conjectures (Conj 8, 10, 11, 13, 15, 16, 17) are proved in **specification-independent `_general` form** quantified over ANY sequence satisfying `IsPowerSeriesInv` (and for Conj 17, `barrySeq17_eq_series` explicitly proves that `barrySeq17` equals the Cauchy product coefficients of $1 + x r(x^2)/(1 - x^2 r(x^2))$).
3. **Rueppel & Binary-Run Combinatorial Sequences:**
   - `rueppel` / `R` are proved equivalent to the exact power-of-two predicate `∃ k, n = 2^k - 1` (`rueppel_eq_one_iff`, `rueppel_eq_zero_iff`, `R_eq_true_iff`).
   - `runsOfOnes n` counts maximal blocks of `1`s via LSB recursion (`runsOfOnes_two_mul`, `runsOfOnes_two_mul_add_one`), and `a268411 n = runsOfOnes n % 2`.
   - `a005811` counts total binary runs (`a005811 0 = 0`, `a005811 1 = 1`, increments iff LSB differs from next bit); `a037834 n = a005811 n - 1` (exact for $n=0$ too since `0 - 1 = 0` in `Nat`, matching OEIS `A037834(0)=0, A037834(1)=0`).
   - `a088748` is defined directly by OEIS `A088748`'s mirror-and-increment recurrence (`a(0)=1`, `a(2^k + j) = a(2^k - 1 - j) + 1`), and `a088748_eq_one_add_a005811` proves non-trivially that `a088748 n = 1 + a005811 n` for all $n$.
   - `paperfolding n` is defined via `oddPart (n + 1)`: writing $n + 1 = 2^\nu (2m + 1)$, `paperfolding n = 1` iff $m$ is even, which matches OEIS `A014577(n)` (`1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, ...`) identically.
4. **No `Nat` Subtraction Underflow Traps:**
   - Checked `n * (n - 1) / 2` in Conj 8 (at $n=0$: `0 * 0 / 2 = 0 = C(0,2)`), `barry_conjecture_4` and `barry_conjecture_15`/`16` (explicitly guarded by `1 ≤ n`), `H0_rbc_even` (`2 * n - 2` only evaluated in the `n % 2 ≠ 0` branch where $n \ge 1$), and `S_T_rueppel_pos` (`1 ≤ m`). All clean.

---

## 5. Algebraic Audit of `verify_wave_companion.py` & JCTA Scope Recommendation

### 5.1 Mathematical Verification of Part 2 (`verify_wave_companion.py`)
Every algebraic theorem in `verify_wave_companion.py` was independently re-derived and verified for **all** $m$ / $L \ge 1$ (not just the finite sizes SymPy checks):

1. **Unimodularity & Exact Frobenius Sparsity ($\forall m \ge 1$):**
   - $|\det H_m(r)| = 1$ follows from `rueppel_H0_exact` ($H_m^{(0)}(r) = (-1)^{\lfloor m/2 \rfloor}$).
   - $\|H_m(r)\|_F^2 = 2m - 1$ holds for **every** $m \ge 1$ (not only powers of $2$): letting $2^L \le m < 2^{L+1}$, anti-diagonals $s = 2^k - 1$ for $0 \le k \le L$ contribute $\sum_{k=0}^L 2^k = 2^{L+1} - 1$ ones, and when $m > 2^L$ the single additional anti-diagonal $s = 2^{L+1} - 1 \le 2m - 2$ contributes $2m - 1 - (2^{L+1} - 1) = 2m - 2^{L+1}$ ones, telescoping identically to $2m - 1$.
   - The AM–GM + Eckart–Young lower bounds $\sigma_{Q+1} \ge (Q/(2m-1))^{Q/(2(m-Q))}$ and $\sum_{j=Q+1}^m \sigma_j^2 \ge (m-Q)(Q/(2m-1))^{Q/(m-Q)}$ are algebraically airtight.
2. **Dyadic Weighted Rueppel Block Identity ($\forall L \ge 1$, nonzero $a_0, \dots, a_L$):**
   - For $m = 2^L$, $n = m/2 = 2^{L-1}$, $H_{2^L}(a) = \begin{pmatrix} A & a_L J_n \\ a_L J_n & 0 \end{pmatrix}$ where $A = H_{2^{L-1}}(a) = A^\top$ and $J_n$ is the $n \times n$ exchange matrix ($J_n^2 = I_n$).
   - With $\Omega_L = \begin{pmatrix} 0 & J_n \\ -J_n & 0 \end{pmatrix} \in O(m) \cap Sp(m)$ (checking $\Omega_L^\top \Omega_L = I_m$ and $\Omega_L^\top J_{\mathrm{symp}} \Omega_L = J_{\mathrm{symp}}$), direct block multiplication gives
     $$\Omega_L^\top H_{2^L}(a)\,\Omega_L H_{2^L}(a) + a_L^2 I_m = 0 \qquad (\text{equivalently } H_{2^L}(a)^{-1} = -a_L^{-2}\,\Omega_L^\top H_{2^L}(a)\,\Omega_L).$$
   - **Terminology Catch (see P1-5):** $\Omega_L^2 = -I_m \ne +I_m$, so $\Omega_L$ is an **orthogonal-symplectic complex structure / anti-involution** (NOT an involution!). What *is* an involution is the similarity conjugation $X \mapsto \Omega_L^\top X \Omega_L$ (and the anti-symplectic map $H \mapsto -a_L^2 \Omega_L^\top H^{-1} \Omega_L$).
   - **Exact Spectral Gap ($\forall L \ge 1$):** By Schur complement on the bottom-right block $\pm a_L I_n$,
     $$\det\bigl(H_{2^L}(a) \pm a_L I_{2^L}\bigr) = (\pm a_L)^{2^{L-1}} \det\Bigl(A \pm a_L I_n - (a_L J_n)(\pm a_L I_n)^{-1}(a_L J_n)\Bigr) = (\pm a_L)^{2^{L-1}} \det\bigl(H_{2^{L-1}}(a)\bigr) = (\pm 1)^{2^{L-1}} (-1)^{\mathbf{1}_{L=2}} a_{L-1}^{2^{L-1}} a_L^{2^{L-1}} \ne 0.$$
     Hence no eigenvalue of the real symmetric matrix $H_{2^L}(a)$ equals $\pm a_L$, so eigenvalues pair as $(\lambda, -a_L^2/\lambda)$ with a strict singular-value gap $\sigma_{m/2} > |a_L| > \sigma_{m/2+1}$ and reciprocal pairing $\sigma_k \sigma_{m+1-k} = a_L^2$.
   - **Exact Hyperbolic Energy & Tightened Tail Bounds:** $\sum_{k=1}^{m/2} (\sigma_k - a_L^2/\sigma_k)^2 = \operatorname{tr}(H_{2^L}(a)^2) - m a_L^2 = \sum_{j=0}^{L-1} 2^j a_j^2$. At unit weights ($a_j = 1$), both the $\sigma_{Q+1}$ bound ($1$ for $Q < m/2$, $2/(\sqrt{4+u^2}+u)$ with $u = \sqrt{(m-1)/(m-Q)}$ for $Q \ge m/2$) and the quadratic Cauchy–Schwarz Frobenius tail bound (`verify_wave_companion.py` L136–169, ratio `483,264,215.66×` at $m=64, Q=63$) are elementary and airtight (the Z3 NLSAT call simply confirms the elementary quadratic inequality $S(B-S) \ge r^2 \implies S \ge (B - \sqrt{B^2 - 4r^2})/2$).

### 5.2 JCTA Scope Recommendation
- **Recommended JCTA Architecture:** Focus the JCTA manuscript **squarely on the complete 11/11 resolution of Paul Barry's `arXiv:2107.00442` conjectures** (plus the unnumbered Catalan mod-2 corollary and both sign variants of Conjectures 15/16) via the unified exact-$\mathbb{Z}$ / $\mathbb{F}_2$ algebraic engine (even–odd parity conjugation, Toeplitz–Hankel power-series inversion lemmas, rank-1 off-diagonal reduction U1, top-left perturbation U2, bordered Desnanot–Jacobi condensation, and reflected-Pascal $\mathbb{F}_2$ congruence).
- **Optional Closing Section:** The **purely algebraic matrix-structure theorem** on weighted dyadic Rueppel Hankel matrices $H_{2^L}(a)$ (exact orthogonal-symplectic complex structure $\Omega_L^\top H \Omega_L H = -a_L^2 I$, Schur-complement spectral gap $\det(H \pm a_L I) = (\pm a_L)^{2^{L-1}} \det H_{2^{L-1}}(a) \ne 0$, reciprocal singular-value pairing, and hyperbolic energy) is short (~1 page), self-contained, and genuinely fits JCTA's algebraic combinatorics readership.
- **Exclude from JCTA:** Keep the **Linear SSM / ML inapproximability barrier**, Eckart–Young numerical table, Z3 NLSAT framing, and `4.83 × 10^8×` tightening benchmark **out of the JCTA paper** (publish separately in a signal-processing / ML-theory note if desired). Mixing ML state-space model framing into a JCTA combinatorics paper risks distracting referees from the clean 11/11 combinatorial theorem.

---

## 6. P1 & P2 Findings / Guardrails for Manuscript Drafting

### P1 Guardrails (Must Be Explicitly Addressed in the JCTA Manuscript)

1. **P1-1 (Conjectures 15 & 16 — Denominator Sign Typo in Barry's Paper & Unified Proof of Both Signs):**
   - In `arXiv:2107.00442` Example 14 (`rconj_1.tex` L219–240), Barry's header (L219), sequence expansion `1, -1, 1, 0, 1, 0, 2, 0, 3, 0, 6, 0, 10, 0, 18, 0, 31, 0, ...` (L226), and Hankel transform `1, 0, -1, -2, 1, 2, 3, -2, 1, 2, 3, ...` (L228) belong to $A_{15/16}^-(x) = 1 \pm x + \frac{x^2}{1 - x^2 r(x^2)}$, whereas Conjectures 15 & 16 (L230, L239) print $A_{15/16}^+(x) = 1 \pm x + \frac{x^2}{1 + x^2 r(x^2)}$ (parallel to Barry's Catalan sign typo `1/(1+x^2 c(x^2)) = c(x^2)` in L221) and omit "signed version of" as well as the $n = 0$ exception ($h_0 = 1$).
   - `BarryRueppelRunsHankel.lean` formally proves the literal printed `+` denominator (`barry_conjecture_15`, `barry_conjecture_16`, `barry_conjecture_15_16_signed`).
   - **Blind-critic verification:** Both denominators satisfy $|h_n| = \mathrm{A005811}(n-1)$ for all $n \ge 1$! Specifically, for $f^- = (1 - x r(x))^{-1}$, Lemma U4 gives $H_m^{(0)}(1 + x f^-) = H_{m-1}^{(0)}(r) - H_{m-2}^{(2)}(r) = \mathbf{1}_{2 \nmid m} (-1)^{(m-1)/2}$, and combining this with U1 and our already-Lean-proved $H_q^{(0)}(1 - x r(x)) = (-1)^{q-1 + \binom{q}{2} + \mathrm{runs}_1(q-1)}(1 + \mathrm{A005811}(q-1))$ yields
     $$h_n\Bigl(1 \pm x + \frac{x^2}{1 - x^2 r(x^2)}\Bigr) = (-1)^n\, h_n\Bigl(1 \pm x + \frac{x^2}{1 + x^2 r(x^2)}\Bigr) = (-1)^{1 + \binom{n}{2} + \mathrm{runs}_1(n-1)}\,\mathrm{A005811}(n-1) \qquad (\forall n \ge 1).$$
   - **Action:** Prove **both** denominator signs in the JCTA manuscript so neither Barry's literal text nor his Example 14 numerical table is left unresolved, while transparently stating that the Lean file formalizes the literal `+` denominator (and every ingredient for `-` is already formalized in `BarryRueppelFinalTrio.lean`).

2. **P1-2 (Conjecture 11 — Sign Typo in Barry's Prose Table & Free Catalan Mod-2 Corollary):**
   - Barry's displayed integer Hankel transforms in Example 9 (L199 for Catalan: `1, -2, -1, -1, 7, 11, 38, ...`; L203 for Rueppel: `1, -2, -1, 1, 1, 1, -2, 1, ...`) are actually those of $1 - x - \frac{x^2}{c(x^2)}$ and $1 - x - \frac{x^2}{r(x^2)}$, whereas the literal printed $1 - x + \frac{x^2}{r(x^2)}$ has Hankel transform `1, 0, -1, 1, -1, -1, 0, 1, ...`.
   - Over $\mathbb{F}_2$, all four series $1 \pm x \pm \frac{x^2}{r(x^2)}$ and $1 \pm x \pm \frac{x^2}{c(x^2)}$ coincide identically (since $-1 \equiv 1$ and $C_n \equiv r_n \pmod 2$).
   - **Action:** Note this sign discrepancy explicitly and record Barry's unnumbered Catalan mod-2 conjecture (`rconj_1.tex` L198–201) as an immediate Corollary of Theorem 11.

3. **P1-3 (Errata & Base-Case Conventions on Conjectures 4, 15/16, 17, 22):**
   - **Conjecture 4 & Conjectures 15/16:** State explicitly that $h_0 = 1$, while the signed $\mathrm{A037834}(n)$ and $\mathrm{A005811}(n-1)$ identities hold for all $n \ge 1$.
   - **Conjecture 17:** Document Barry's duplicate-factor typo `(x - x^2)` in the displayed numerator `1 - (x^2 - x) r(x^2) (x - x^2)` (whose literal Hankel transform begins `1, 2, -2, -33, -82, 408, ...`), confirming that his coefficient sequence and Hankel transform correspond unambiguously to $A_{17}(x) = 1 + \frac{x r(x^2)}{1 - x^2 r(x^2)} = \frac{1 + (x - x^2) r(x^2)}{1 - x^2 r(x^2)}$.
   - **Conjecture 22:** Document that Barry's printed $|h_n| = \sqrt{|H_{n+1}| - |H_n|}$ omits the outer absolute value (e.g. $|H_3|-|H_2| = 0 - 1 = -1$ at $n=2$), and highlight our sharper exact signed law $h_n^2 = (-1)^{n+1}(|H_{n+1}| - |H_n|)$ ($\forall n \ge 0$).

4. **P1-4 (Conjecture 18 — Honest Attribution of Classical Heilermann–Wall S-Fraction Bridge):**
   - State clearly in the formalization section that `BarryRueppelFinalTrio.lean` machine-checks the exact closed forms `H0_rbc_even`, `H0_rbc_odd`, `H1_rbc_split` (implying $H_m^{(0)}(r_{b,c}) \ne 0$ and $H_m^{(1)}(r_{b,c}) \ne 0$ for all $m \ge 1$ whenever $b, c \ne 0$) and all four cleared-denominator Hankel-ratio identities (`barry_conjecture_18_bullet1..4`), while the classical Heilermann (1846) / Wall (2001) / Krattenthaler (2005) theorem identifying those ratios with the unique S-fraction coefficients $s_{b,c}(n)$ is cited externally rather than formalized in Lean.
   - Do not confuse Barry's buggy informal closed form in `rconj_1.tex` L286–287 (which accidentally omits $1/b$) with Conjecture 18 itself (the four bullet identities in L274–284).

5. **P1-5 (Matrix Terminology if Including Dyadic Section):**
   - Since $\Omega_L^2 = -I_m$, refer to $\Omega_L \in O(m) \cap Sp(m)$ as an **orthogonal-symplectic complex structure** (or **anti-involution**), not an "involution"; reserve "involution" for the conjugation map $X \mapsto \Omega_L^\top X \Omega_L$ or the anti-symplectic map $H \mapsto -a_L^2 \Omega_L^\top H^{-1} \Omega_L$.

### P2 Minor Hygiene & Editorial Notes
- **P2-1 (Python Dependencies):** Unlike `verify_all.py` (pure Python stdlib), `verify_wave_companion.py` requires `numpy`, `sympy`, and `z3` (fails under bare system `python3`). Note this clearly in the repository documentation if citing both scripts.
- **P2-2 (Barry's Informal `A043725` Remark after Conjecture 8):** In `rconj_1.tex` L184, Barry speculates that the sign changes of $\frac{(-1)^{\binom{n}{2}} - h_n^{(8)}}{2}$ are governed by `A043725`. Our exact signed law `barry_conjecture_8_signed` shows the sign of every nonzero entry is simply $(-1)^{\binom{n}{2}}$ (period $4$ in $n$), disproving the `A043725` heuristic — a nice one-sentence remark for the paper.
- **P2-3 (Unified Indexing Convention):** Fix $H_m^{(s)}(a) = \det(a_{i+j+s})_{0 \le i,j < m}$ and $h_n(a) = H_{n+1}^{(0)}(a)$ at the start of Section 2 to avoid confusion between Barry's $n$-indexed $(n+1)\times(n+1)$ Hankel transforms and the $m \times m$ recursive formulas.
- **P2-4 (Literature Context):** Cite Barry's prior `arXiv:2005.04066` and Allouche–Han–Shallit (*J. Number Theory* **228** (2021), 108–132, which resolved the earlier 2020 conjectures) alongside Krattenthaler (2005), Wall (2001), Bacher (`math/0406340`), and Allouche–Han–Niederreiter (*Finite Fields Appl.* **68** (2020)) to situate the paper cleanly for JCTA.
