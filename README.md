# Complete Machine-Checked Resolution of All 11 Barry–Rueppel Hankel Conjectures (`arXiv:2107.00442`) & Unimodular Anti-Symplectic Hankel SSM Barrier (`DOI-74`)

**Author:** Josh Roberts (Independent Researcher, ORCID: [`0009-0005-6232-3934`](https://orcid.org/0009-0005-6232-3934))  
**License:** MIT (`LICENSE`)

Consolidated flagship repository uniting all four standalone Lean 4.36.0 proofs resolving **11 / 11 (100%)** of Paul Barry's Rueppel/Hankel determinant conjectures from `arXiv:2107.00442`, together with the self-contained **Unimodular Anti-Symplectic Hankel State-Space Model (SSM) Inapproximability Companion** (`verify_wave_companion.py`).

## Part 1 — Complete Lean 4.36.0 Resolution (11 / 11 Conjectures)

1. `barry-rueppel-hankel/BarryRueppelHankel.lean`
2. `barry-rueppel-exact-hankel/BarryRueppelExactHankel.lean` (Conjectures 8, 10, 23)
3. `barry-rueppel-runs-hankel/BarryRueppelRunsHankel.lean` (Conjectures 4, 13, 15, 16)
4. `barry-rueppel-final-trio/BarryRueppelFinalTrio.lean` (Conjectures 17, 18, 22)

## Part 2 — Companion Theorems: Unimodular Anti-Symplectic Hankel SSM Barrier

Combining unimodularity ($|\det H_m(r)| = 1$ for all $m \ge 1$) and exact Frobenius sparsity ($\|H_m(r)\|_F^2 = 2m - 1$) of the power-of-two Rueppel trigger $r_t = \mathbf{1}_{t+1 \in 2^{\mathbb{Z}_{\ge 0}}}$ with dyadic block symmetry yields two self-contained downstream theorems verified in [`verify_wave_companion.py`](verify_wave_companion.py) (`verify_wave_companion_receipt.json`):

1. **Unimodular-Hankel Linear SSM Inapproximability Barrier:** No rank-$Q$ causal LTI recurrence / linear SSM over $\mathbb{C}$ can approximate the $O(\log m)$-sparse Rueppel trigger at horizon $m > Q$: split-spectrum AM–GM + Eckart–Young yields $\|H_m(r) - H_m(h)\|_2 \ge (Q/(2m-1))^{Q/(2(m-Q))}$ (verified at $m = 64$: analytical lower bounds `0.9352` at $Q=2$ and `0.7080` at $Q=16$ strictly under actual SVD `2.7355` and `1.5044`).
2. **Dyadic Anti-Symplectic Involution & $4.83 \times 10^8\times$ Tightened Barrier:** For every dyadic horizon $m = 2^L$ and nonzero weights $a_0,\dots,a_L$, the orthogonal-symplectic involution $\Omega_L \in O(m) \cap Sp(m)$ obeys the exact matrix identity
   $$\Omega_L^\top H_{2^L}(a)\,\Omega_L H_{2^L}(a) + a_L^2 I_m = 0,$$
   pairing singular values reciprocally ($\sigma_k \sigma_{m+1-k} = a_L^2$) with a strict spectral gap at $a_L$ ($\det(H \pm a_L I) = \pm a_{L-1}^{m/2} a_L^{m/2} \neq 0$) and exact hyperbolic energy $\operatorname{tr}(H^2) - m a_L^2 = \sum_{j=0}^{L-1} 2^j a_j^2$. Combining this pairing with a Z3 NLSAT-proved Cauchy–Schwarz Frobenius tail bound (`0` violations across $m \in \{4, 8, 16, 32, 64\}$) forces $\sigma_{Q+1} \ge 1$ for all $Q < m/2$ and tightens the $m = 64, Q = 63$ spectral lower bound by **$4.83 \times 10^8\times$**.

## Verification
```bash
python3 verify_all.py
python3 verify_wave_companion.py
for f in */*.lean; do lean "$f"; done
```
