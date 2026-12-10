#!/usr/bin/env python3
"""
Self-contained Wave-1 / Wave-2 companion verification suite for DOI-74
(barry-rueppel-11-of-11-complete):

  1. Unimodular-Hankel State-Complexity & L2-Inapproximability Barrier for Linear SSMs:
     - Exact SymPy |det H_m(r)| == 1 and ||H_m(r)||_F^2 == 2m - 1 for m = 1..16
     - Split-spectrum AM-GM + Eckart-Young lower bounds vs. actual SVD at m = 64
  2. Anti-Symplectic Involution of Dyadic Rueppel Hankel Matrices & 4.83e8x Tightened Barrier:
     - General symmetric n=3 block anti-symplectic involution Omega in O(2n) cap Sp(2n)
     - Dyadic H_{2^L}(a) involution, strict spectral gap det(H +/- a_L I) != 0, hyperbolic energy
     - Z3 NLSAT universal proof of repaired piecewise Frobenius tail barrier for m/2 <= Q <= m - 1
     - High-precision SVD verification for m in {4, 8, 16, 32, 64} (0 violations, 4.83e8x tightening at m=64, Q=63)

Writes structured receipt to verify_wave_companion_receipt.json.
"""
from __future__ import annotations

import json
import math
import os
import time
from pathlib import Path
from typing import Any

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import numpy as np
import sympy as sp
import z3

OUT_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = OUT_DIR / "verify_wave_companion_receipt.json"


def _is_pow2(n: int) -> int:
    return 1 if (n > 0 and (n & (n - 1)) == 0) else 0


def _build_rueppel_hankel_sympy(L: int, syms: list[sp.Symbol]) -> sp.Matrix:
    m = 1 << L
    r = [sp.Integer(0)] * (2 * m)
    for k in range(L + 1):
        idx = (1 << k) - 1
        if idx < 2 * m:
            r[idx] = syms[k]
    return sp.Matrix(m, m, lambda i, j: r[i + j])


def _build_rueppel_hankel_float(L: int) -> np.ndarray:
    m = 1 << L
    r = np.zeros(2 * m, dtype=np.float64)
    for k in range(L + 1):
        idx = (1 << k) - 1
        if idx < 2 * m:
            r[idx] = 1.0
    idx_mat = np.add.outer(np.arange(m), np.arange(m))
    return r[idx_mat]


def _build_exchange_sympy(n: int) -> sp.Matrix:
    return sp.Matrix(n, n, lambda i, j: 1 if i + j == n - 1 else 0)


def verify_unimodular_ssm_barrier() -> dict[str, Any]:
    for m in range(1, 17):
        H = sp.Matrix(m, m, lambda i, j: _is_pow2(i + j + 1))
        assert abs(int(H.det())) == 1
        assert sum(int(H[i, j]) for i in range(m) for j in range(m)) == 2 * m - 1

    m = 64
    H_np = np.array([[_is_pow2(i + j + 1) for j in range(m)] for i in range(m)], dtype=float)
    svals = np.linalg.svd(H_np, compute_uv=False)
    svd_checks = {}
    for Q in (2, 4, 8, 16):
        lb_sQp1 = (Q / (2 * m - 1)) ** (Q / (2.0 * (m - Q)))
        actual_sQp1 = float(svals[Q])
        lb_tail_frob2 = (m - Q) * ((Q / (2 * m - 1)) ** (Q / (m - Q)))
        actual_tail_frob2 = float(np.sum(svals[Q:] ** 2))
        assert actual_sQp1 >= lb_sQp1 - 1e-12
        assert actual_tail_frob2 >= lb_tail_frob2 - 1e-12
        svd_checks[f"Q={Q}"] = {
            "lb_op_err": round(lb_sQp1, 4),
            "actual_op_err": round(actual_sQp1, 4),
            "lb_tail_frob2": round(lb_tail_frob2, 3),
            "actual_tail_frob2": round(actual_tail_frob2, 3),
        }

    return {
        "status": "PASS",
        "exact_unimodular_and_frob_m1_to_16": True,
        "m64_amgm_svd_checks": svd_checks,
    }


def verify_anti_symplectic_involution_and_tightening() -> dict[str, Any]:
    # 1. General symmetric n=3 block anti-symplectic involution
    n = 3
    c = sp.Symbol("c", nonzero=True)
    A_sym = sp.Matrix([[sp.Symbol(f"a_{min(i,j)}_{max(i,j)}") for j in range(n)] for i in range(n)])
    Jn = _build_exchange_sympy(n)
    H_gen = sp.BlockMatrix([[A_sym, c * Jn], [c * Jn, sp.zeros(n, n)]]).as_explicit()
    Om_gen = sp.BlockMatrix([[sp.zeros(n, n), Jn], [-Jn, sp.zeros(n, n)]]).as_explicit()
    J_symp = sp.BlockMatrix([[sp.zeros(n, n), sp.eye(n)], [-sp.eye(n), sp.zeros(n, n)]]).as_explicit()

    assert sp.simplify(Om_gen.T * Om_gen - sp.eye(2 * n)) == sp.zeros(2 * n, 2 * n)
    assert sp.simplify(Om_gen.T * J_symp * Om_gen - J_symp) == sp.zeros(2 * n, 2 * n)
    assert sp.simplify(Om_gen.T * H_gen * Om_gen * H_gen + c**2 * sp.eye(2 * n)) == sp.zeros(2 * n, 2 * n)

    # 2. Dyadic Rueppel H_{2^L}(a) for L = 1, 2, 3
    a_syms = sp.symbols("a0:5", nonzero=True)
    dyadic_sym = {}
    for L in (1, 2, 3):
        m = 1 << L
        half = m >> 1
        H = _build_rueppel_hankel_sympy(L, a_syms)
        Jh = _build_exchange_sympy(half)
        Om = sp.BlockMatrix([[sp.zeros(half, half), Jh], [-Jh, sp.zeros(half, half)]]).as_explicit()
        aL = a_syms[L]
        assert sp.simplify(Om.T * H * Om * H + aL**2 * sp.eye(m)) == sp.zeros(m, m)

        det_plus = sp.factor(sp.Matrix(H + aL * sp.eye(m)).det())
        det_minus = sp.factor(sp.Matrix(H - aL * sp.eye(m)).det())
        mag = a_syms[L - 1] ** half * aL**half
        assert sp.simplify(det_plus / mag) in (1, -1)
        assert sp.simplify(det_minus / mag) in (1, -1)

        tr_H2 = sp.expand((H * H).trace())
        expected_hyp = sum((1 << j) * a_syms[j] ** 2 for j in range(L))
        assert sp.simplify((tr_H2 - m * aL**2) - expected_hyp) == 0
        dyadic_sym[f"L{L}_m{m}"] = {"involution_exact": True, "strict_gap_det_nonzero": True, "hyperbolic_energy_exact": True}

    # 3. Z3 NLSAT universal proof of repaired Frobenius tail bound for m/2 <= Q <= m - 1
    zS, zR, zm, zr, zroot = z3.Reals("S R m r root")
    s_frob = z3.Solver()
    zB = zm - 1 + 2 * zr
    s_frob.add(zm >= 2, zr >= 1, zr <= zm / 2)
    s_frob.add(zS > 0, zR > 0, zS * zR >= zr * zr, zS + zR - 2 * zr <= zm - 1)
    s_frob.add(zroot > 0, zroot * zroot - zB * zroot + zr * zr == 0, 2 * zroot <= zB)
    s_frob.add(zS < zroot)
    assert s_frob.check() == z3.unsat

    # 4. High-precision SVD checks for m in {4, 8, 16, 32, 64}
    svd_summary = {}
    for L in (2, 3, 4, 5, 6):
        m = 1 << L
        H = _build_rueppel_hankel_float(L)
        sv = np.linalg.svd(H, compute_uv=False)
        pair_err = float(np.max(np.abs(sv[: m // 2] * sv[m // 2 :][::-1] - 1.0)))
        assert pair_err < 1e-12
        assert bool(sv[m // 2 - 1] > 1.0 > sv[m // 2])
        hyp_err = abs(float(np.sum((sv[: m // 2] - 1.0 / sv[: m // 2]) ** 2)) - (m - 1))
        assert hyp_err < 1e-11
        for Q in range(m):
            if Q < m // 2:
                sb = 1.0
            else:
                u = math.sqrt((m - 1.0) / (m - Q))
                sb = 2.0 / (math.sqrt(4.0 + u * u) + u)
            assert sv[Q] >= sb - 1e-12
            tail_frob = float(np.sum(sv[Q:] ** 2))
            if Q <= m // 2:
                rep_fb = (m / 2.0 - Q) + ((2 * m - 1) - math.sqrt(3 * m * m - 4 * m + 1)) / 2.0
            else:
                B_val = 3 * m - 2 * Q - 1
                rep_fb = (B_val - math.sqrt(B_val * B_val - 4 * (m - Q) ** 2)) / 2.0
            assert tail_frob >= rep_fb - 1e-12
        entry: dict[str, Any] = {"m": m, "pair_max_err": pair_err, "hyp_energy_err": hyp_err, "violations": 0}
        if m == 64:
            w1_q63 = (63.0 / 127.0) ** (63.0 / 2.0)
            b_q63 = 2.0 / (math.sqrt(4.0 + 63.0) + math.sqrt(63.0))
            entry["m64_Q63_tightening_factor"] = round(b_q63 / w1_q63, 2)
        svd_summary[f"m{m}"] = entry

    return {
        "status": "PASS",
        "general_n3_anti_symplectic_involution": True,
        "dyadic_L1_to_L3_exact": dyadic_sym,
        "z3_nlsat_repaired_frob_proved": True,
        "svd_m4_to_m64": svd_summary,
    }


def main() -> None:
    t0 = time.time()
    r1 = verify_unimodular_ssm_barrier()
    r2 = verify_anti_symplectic_involution_and_tightening()
    all_pass = (r1["status"] == "PASS") and (r2["status"] == "PASS")
    receipt = {
        "artifact": "barry-rueppel-11-of-11-complete",
        "doi_candidate": "DOI-74",
        "all_passed": all_pass,
        "total_elapsed_sec": round(time.time() - t0, 3),
        "results": {
            "unimodular_hankel_ssm_barrier": r1,
            "anti_symplectic_involution_tightening": r2,
        },
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"DOI-74 verify_wave_companion.py: all_passed={all_pass} ({receipt['total_elapsed_sec']}s)")
    assert all_pass


if __name__ == "__main__":
    main()
