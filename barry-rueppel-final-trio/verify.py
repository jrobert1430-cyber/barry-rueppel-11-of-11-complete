#!/usr/bin/env python3
"""Zero-dependency verifier for Paul Barry's Conjectures 17, 18, and 22 (arXiv:2107.00442)."""

import os
import re
import subprocess
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_FILE = os.path.join(HERE, "BarryRueppelFinalTrio.lean")


def rueppel(n: int) -> int:
    return 1 if (n & (n + 1)) == 0 else 0


def runs_of_ones(n: int) -> int:
    c, prev = 0, 0
    while n > 0:
        b = n & 1
        if b == 1 and prev == 0:
            c += 1
        prev = b
        n >>= 1
    return c


def a005811(n: int) -> int:
    if n <= 0:
        return 0
    s = bin(n)[2:]
    return 1 + sum(s[i] != s[i - 1] for i in range(1, len(s)))


def a088748(n: int) -> int:
    # OEIS A088748 mirror-and-increment definition: a(0) = 1; a(2^k + j) = a(2^k - 1 - j) + 1
    if n == 0:
        return 1
    k = n.bit_length() - 1
    p = 1 << k
    return a088748(2 * p - 1 - n) + 1


def paperfolding(n: int) -> int:
    # A014577(n) for n >= 0
    m = n + 1
    while m % 2 == 0:
        m //= 2
    return 1 if ((m // 2) % 2 == 0) else 0


def inv_series_int(g: list[int]) -> list[int]:
    assert g[0] == 1
    f = [0] * len(g)
    f[0] = 1
    for n in range(1, len(g)):
        f[n] = -sum(g[i] * f[n - i] for i in range(1, n + 1))
    return f


def mul_series(a: list[int], b: list[int]) -> list[int]:
    n = len(a)
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(n)]


def det_int(mat: list[list[int]]) -> int:
    n = len(mat)
    if n == 0:
        return 1
    A = [row[:] for row in mat]
    sign, prev = 1, 1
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


def hdet(seq: list[int], m: int, s: int = 0) -> int:
    return det_int([[seq[i + j + s] for j in range(m)] for i in range(m)])


def check_conj17():
    M = 80
    r = [rueppel(i) for i in range(M)]
    rx2 = [r[i // 2] if i % 2 == 0 else 0 for i in range(M)]
    denom = [1 if i == 0 else (-rx2[i - 2] if i >= 2 else 0) for i in range(M)]
    inv_d = inv_series_int(denom)
    xrx2 = [0] + rx2[:-1]
    a17 = mul_series(xrx2, inv_d)
    a17[0] += 1

    # Verify A088748(n) == 1 + A005811(n) for n = 0..255
    for n in range(256):
        assert a088748(n) == 1 + a005811(n)

    # Verify exact signed H_{n+1}^{(0)}(1 - x r(x))
    g_minus = [1] + [-r[i] for i in range(M - 1)]
    for n in range(34):
        val = hdet(g_minus, n + 1, 0)
        exp = ((-1) ** (n + n * (n + 1) // 2 + runs_of_ones(n))) * (1 + a005811(n))
        assert val == exp, f"H(1-xr) mismatch at n={n}: {val} vs {exp}"

    # Verify h_{2n} and h_{2n-1} of A17
    for n in range(18):
        h_even = hdet(a17, 2 * n + 1, 0)
        assert h_even == ((-1) ** n) * (a088748(n) ** 2), f"Conj 17 even mismatch at n={n}"
        if n >= 1:
            h_odd = hdet(a17, 2 * n, 0)
            assert h_odd == ((-1) ** n), f"Conj 17 odd mismatch at n={n}"
    print("[PASS 1] Conjecture 17 exact signed H(1-xr), h_{2n}, h_{2n-1}, and A088748 == 1+A005811 verified")


def check_conj18():
    M = 50
    r = [rueppel(i) for i in range(M)]

    def H1_r(m: int) -> int:
        return (-1) ** (m * (m + 1) // 2 + runs_of_ones(m))

    for n in range(200):
        assert H1_r(2 * n + 1) * H1_r(2 * n + 2) == 2 * paperfolding(n) - 1

    for b, c in ((1, 1), (2, 1), (3, 5), (-2, 7)):
        rbc = [1 if i == 0 else (c if i == 1 else b * r[i]) for i in range(M)]
        H0 = [hdet(rbc, m, 0) for m in range(20)]
        H1 = [hdet(rbc, m, 1) for m in range(20)]
        for m in range(20):
            k, r4 = divmod(m, 4)
            exp0 = [b ** (4 * k), b ** (4 * k), -(b ** (4 * k)) * c * c, -(b ** (4 * k + 2))][r4]
            assert H0[m] == exp0
            p, q = (m + 1) // 2, m // 2
            detC = ((-1) ** (p // 2)) * (b ** p if p % 2 == 0 else c * (b ** (p - 1)))
            exp1 = detC * (b ** q) * H1_r(q)
            assert H1[m] == exp1
        for k in range(18):
            j = k // 2
            s_val = (
                Fraction(H1[j + 1] * H0[j], H1[j] * H0[j + 1])
                if k % 2 == 0
                else Fraction(H0[j + 2] * H1[j], H0[j + 1] * H1[j + 1])
            )
            n, r8 = divmod(k, 8)
            if r8 in (0, 5):
                exp_s = Fraction(c)
            elif r8 in (1, 4):
                exp_s = Fraction(-c)
            elif r8 == 3:
                exp_s = Fraction(((-1) ** n) * b, c * c)
            elif r8 == 2:
                exp_s = -Fraction(((-1) ** n) * b, c * c)
            elif r8 == 7:
                exp_s = Fraction(2 * paperfolding(n) - 1, b)
            else:
                exp_s = -Fraction(2 * paperfolding(n) - 1, b)
            assert s_val == exp_s, f"Conj 18 mismatch for (b,c)=({b},{c}), k={k}: {s_val} vs {exp_s}"
    print("[PASS 2] Conjecture 18 exact H0/H1(r_{b,c}), paper-folding identity, and all 4 Stieltjes bullets verified")


def check_conj22():
    M = 90
    r = [rueppel(i) for i in range(M)]
    c_seq = [1 - r[i] for i in range(M)]
    d_seq = [r[i + 1] - r[i] for i in range(M - 1)]

    # Universal Desnanot-Jacobi identity on arbitrary Z sequence
    arb = [2, -1, 3, 5, -2, 7, 1, 4, -3, 2, 6, -5, 1, 3, -2, 4, 5, -1, 2, 3, 1]
    for n in range(9):
        Hn = hdet([1 - x for x in arb], n + 1)
        Hn1 = hdet([1 - x for x in arb], n + 2)
        hn = hdet([arb[i + 1] - arb[i] for i in range(len(arb) - 1)], n + 1)
        assert hn * hn == ((-1) ** (n + 1)) * (Hn1 * hdet(arb, n + 1) + Hn * hdet(arb, n + 2))

    # Exact-Z determinant recurrences for S_m, T_n, u_m
    def S_det(m: int) -> int:
        return 1 - ((-1) ** m) * hdet(r, m, 0) * hdet(c_seq, m, 0)

    def T_det(n: int) -> int:
        return 0 if n == 0 else 1 - ((-1) ** n) * hdet(r, n, 1) * hdet(c_seq, n, 1)

    def u_det(m: int) -> int:
        mat = [[1 if j == 0 else r[i + j] for j in range(m)] for i in range(m)]
        return hdet(r, m, 0) * det_int(mat)

    for n in range(1, 18):
        assert u_det(2 * n) == u_det(n)
        assert S_det(2 * n) == 2 * S_det(n) - u_det(n) ** 2
        assert S_det(2 * n + 1) - u_det(2 * n + 1) ** 2 == 2 * T_det(n)
        assert T_det(n) == S_det((n + 1) // 2) + T_det(n // 2)

    # Exact signed Conjecture 22 identity
    H = [hdet(c_seq, n + 1, 0) for n in range(36)]
    h = [hdet(d_seq, n + 1, 0) for n in range(35)]
    for n in range(35):
        assert ((-1) ** (n // 2)) * H[n] >= 0
        assert h[n] * h[n] == ((-1) ** (n + 1)) * (abs(H[n + 1]) - abs(H[n]))
    print("[PASS 3] Conjecture 22 universal Desnanot-Jacobi, S_m/T_n/u_m exact-Z identities, and signed law verified")


def check_lean():
    assert os.path.exists(LEAN_FILE), f"Missing {LEAN_FILE}"
    with open(LEAN_FILE, "r", encoding="utf-8") as f:
        src = f.read()
    lines = src.splitlines()
    code_only = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    for kw in (r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"^\s*axiom\b", r"^\s*import\b"):
        m = re.search(kw, code_only, flags=re.MULTILINE)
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
    ax_matches = list(re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", res.stdout, flags=re.DOTALL))
    assert len(ax_matches) >= 21, f"Expected >=21 axiom reports, got {len(ax_matches)}"
    for m in ax_matches:
        used = {x.strip() for x in m.group(1).split(",") if x.strip()}
        assert used <= allowed, f"Disallowed axioms in: {m.group(0)}"
    print(f"[PASS 5] Standalone Lean 4.36.0 (-DwarningAsError=true) RC=0 & strict axioms verified ({len(ax_matches)} theorems)")


if __name__ == "__main__":
    check_conj17()
    check_conj18()
    check_conj22()
    check_lean()
    print("ALL FINAL-TRIO VERIFIER CHECKS PASSED!")
