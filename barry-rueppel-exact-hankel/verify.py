#!/usr/bin/env python3
"""Zero-dependency verifier for Paul Barry's Conjectures 8, 10, and 23 (arXiv:2107.00442)."""

import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_FILE = os.path.join(HERE, "BarryRueppelExactHankel.lean")


def rueppel(n: int) -> int:
    # r_n = 1 iff n = 2^k - 1 for some k >= 0 iff (n & (n + 1)) == 0
    return 1 if (n & (n + 1)) == 0 else 0


def runs_of_ones(n: int) -> int:
    c = 0
    prev = 0
    while n > 0:
        b = n & 1
        if b == 1 and prev == 0:
            c += 1
        prev = b
        n >>= 1
    return c


def a268411(n: int) -> int:
    return runs_of_ones(n) % 2


def inv_series(g: list[int]) -> list[int]:
    assert g[0] == 1
    f = [0] * len(g)
    f[0] = 1
    for n in range(1, len(g)):
        f[n] = -sum(g[i] * f[n - i] for i in range(1, n + 1))
    return f


def det_int(M: list[list[int]]) -> int:
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n):
        if A[k][k] == 0:
            piv = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[k][k] * A[i][j] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def hankel_mat(seq: list[int], m: int, shift: int = 0) -> list[list[int]]:
    return [[seq[i + j + shift] for j in range(m)] for i in range(m)]


def mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def toeplitz_lower(g: list[int], m: int) -> list[list[int]]:
    return [[g[i - j] if j <= i else 0 for j in range(m)] for i in range(m)]


def check_step2_matrix_identities():
    N = 64
    r = [rueppel(i) for i in range(N)]
    for name, g in [("r(x)", r), ("1 + x r(x)", [1] + r[:-1])]:
        f = inv_series(g)
        for m in range(1, 18):
            # Shift-0 identity: T_m(g) H_m^(0)(f) = [[1, -v^T], [0, -H_{m-1}^(2)(g)]] * diag(1, T_{m-1}(f)^T)
            lhs = mat_mul(toeplitz_lower(g, m), hankel_mat(f, m, 0))
            B1 = [[0] * m for _ in range(m)]
            B1[0][0] = 1
            for s in range(m - 1):
                B1[0][s + 1] = -g[s + 1]
            for i in range(m - 1):
                for s in range(m - 1):
                    B1[i + 1][s + 1] = -g[i + s + 2]
            U = [[0] * m for _ in range(m)]
            U[0][0] = 1
            for s in range(m - 1):
                for j in range(s, m - 1):
                    U[s + 1][j + 1] = f[j - s]
            rhs = mat_mul(B1, U)
            assert lhs == rhs, f"Shift-0 matrix identity failed for {name}, m={m}"
            assert det_int(hankel_mat(f, m, 0)) == ((-1) ** (m - 1)) * det_int(hankel_mat(g, m - 1, 2))

            # Shift-1 identity: T_m(g) H_m^(1)(f) = - H_m^(1)(g) T_m(f)^T
            lhs1 = mat_mul(toeplitz_lower(g, m), hankel_mat(f, m, 1))
            TfT = [[f[j - i] if i <= j else 0 for j in range(m)] for i in range(m)]
            rhs1 = [[-x for x in row] for row in mat_mul(hankel_mat(g, m, 1), TfT)]
            assert lhs1 == rhs1, f"Shift-1 matrix identity failed for {name}, m={m}"
            assert det_int(hankel_mat(f, m, 1)) == ((-1) ** m) * det_int(hankel_mat(g, m, 1))
    print("[PASS 1] Exact Z Toeplitz-Hankel matrix identities verified for m = 1..17 (r(x) and 1+x*r(x))")


def check_step3_and_conjectures():
    N = 90
    r = [rueppel(i) for i in range(N)]
    c = inv_series(r)
    a8 = inv_series([1] + r[:-1])
    a10 = [0] * N
    a10[0] = 1
    for m in range(N // 2):
        if 2 * m + 1 < N:
            a10[2 * m + 1] = -c[m]

    for m in range(36):
        h0 = det_int(hankel_mat(r, m, 0))
        h1 = det_int(hankel_mat(r, m, 1))
        h2 = det_int(hankel_mat(r, m, 2))
        assert h0 == (-1) ** (m // 2), f"H0(r) mismatch at m={m}"
        assert h1 == (-1) ** (m * (m + 1) // 2 + runs_of_ones(m)), f"H1(r) mismatch at m={m}"
        assert h2 == ((-1) ** (m // 2) if m % 2 == 0 else 0), f"H2(r) mismatch at m={m}"

    for n in range(35):
        # Conjecture 8
        h8 = det_int(hankel_mat(a8, n + 1, 0))
        sign_tri = (-1) ** (n * (n - 1) // 2)
        assert h8 == (-1) ** (n * (n - 1) // 2 + runs_of_ones(n)), f"Conj 8 exact mismatch at n={n}"
        assert (sign_tri - h8) // 2 == sign_tri * a268411(n), f"Conj 8 signed mismatch at n={n}"
        assert abs((sign_tri - h8) // 2) == a268411(n), f"Conj 8 abs mismatch at n={n}"

        # Conjecture 10
        h10 = det_int(hankel_mat(a10, n + 1, 0))
        assert h10 == [1, -1, -1, 0][n % 4], f"Conj 10 mismatch at n={n}"

        # Conjecture 23
        hn_r = det_int(hankel_mat(r, n + 1, 0))
        Hn_r = det_int(hankel_mat(r, n + 1, 1))
        assert (1 + ((-1) ** n) * hn_r * Hn_r) // 2 == a268411(n + 1), f"Conj 23 mismatch at n={n}"

    print("[PASS 2] Exact Z H^(0), H^(1), H^(2) of Rueppel verified for m = 0..35")
    print("[PASS 3] Barry Conjectures 8, 10, and 23 verified EXACTLY over Z for n = 0..34")


def check_lean():
    if not os.path.exists(LEAN_FILE):
        print("[SKIP 4] BarryRueppelExactHankel.lean not created yet")
        return
    with open(LEAN_FILE, "r", encoding="utf-8") as f:
        src = f.read()
    lines = src.splitlines()
    for kw in (r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"^\s*axiom\b", r"^\s*import\b"):
        m = re.search(kw, src, flags=re.MULTILINE)
        assert m is None, f"Forbidden token matching {kw!r} found in {LEAN_FILE}"
    print(f"[PASS 4] Static Lean hygiene clean ({len(lines)} lines, 0 imports/sorry/axiom/native_decide)")

    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.36.0"
    res = subprocess.run(
        ["lean", "-DwarningAsError=true", LEAN_FILE],
        capture_output=True,
        text=True,
        env=env,
        cwd=HERE,
    )
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr, file=sys.stderr)
        sys.exit(res.returncode)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    ax_lines = [ln for ln in res.stdout.splitlines() if "depends on axioms:" in ln]
    assert len(ax_lines) >= 3, f"Expected >=3 axiom reports, got {ax_lines}"
    for ln in ax_lines:
        m = re.search(r"\[(.*)\]", ln)
        used = {x.strip() for x in m.group(1).split(",") if x.strip()} if m else set()
        assert used <= allowed, f"Disallowed axioms in: {ln}"
    print(f"[PASS 5] Standalone Lean 4.36.0 (-DwarningAsError=true) RC=0 & strict axioms verified ({len(ax_lines)} theorems)")


if __name__ == "__main__":
    check_step2_matrix_identities()
    check_step3_and_conjectures()
    check_lean()
    print("ALL VERIFIER CHECKS PASSED!")
