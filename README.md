# Complete Machine-Checked Resolution of All 11 Barry–Rueppel Hankel Conjectures (`arXiv:2107.00442`)

Consolidated flagship repository uniting all four 3-role-verified standalone Lean 4.36.0 proofs resolving **11 / 11 (100%)** of Paul Barry's Rueppel/Hankel determinant conjectures from `arXiv:2107.00442`:

1. `barry-rueppel-hankel/BarryRueppelHankel.lean`
2. `barry-rueppel-exact-hankel/BarryRueppelExactHankel.lean` (Conjectures 8, 10, 23)
3. `barry-rueppel-runs-hankel/BarryRueppelRunsHankel.lean` (Conjectures 4, 13, 15, 16)
4. `barry-rueppel-final-trio/BarryRueppelFinalTrio.lean` (Conjectures 17, 18, 22)

## Verification
```bash
python3 verify_all.py
for f in */*.lean; do lean "$f"; done
```
