#!/usr/bin/env python3
"""Zero-dependency verifier for Paul Barry's Conjectures 4, 13, 15, and 16 (arXiv:2107.00442)."""

import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_FILE = os.path.join(HERE, "BarryRueppelRunsHankel.lean")


def rueppel(n: int) -> int:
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


def a005811(n: int) -> int:
    if n <= 0:
        return 0
    s = bin(n)[2:]
    return 1 + sum(s[i] != s[i - 1] for i in range(1, len(s)))


def a037834(n: int) -> int:
    return max(0, a005811(n) - 1)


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


def hankel_det(seq: list[int], m: int, shift: int = 0) -> int:
    return det_int(hankel_mat(seq, m, shift))


def check_universal_lemmas():
    g = [1, 2, -1, 3, 5, -2, 1, 4, -3, 2, 1, 1, 2, 3, 4, -1, 2, 3, -2, 1]
    f = inv_series(g)
    xg = [0] + g[:-1]
    one_xf = [1] + f[:-1]
    # U3: H_m^(3)(f) = (-1)^(m+1) H_{m+2}^(0)(x g(x))
    for m in range(0, 8):
        assert hankel_det(f, m, 3) == ((-1) ** (m + 1)) * hankel_det(xg, m + 2, 0), f"U3 failed at m={m}"
    # U4: H_m^(0)(1 + x f(x)) = (-1)^(m-1) (H_{m-1}^(1)(g) + H_{m-2}^(3)(g))
    for m in range(2, 9):
        assert hankel_det(one_xf, m, 0) == ((-1) ** (m - 1)) * (
            hankel_det(g, m - 1, 1) + hankel_det(g, m - 2, 3)
        ), f"U4 failed at m={m}"
    print("[PASS 1] Universal lemmas U3 (shift-3 inversion) & U4 (bordered 1+xf) verified on arbitrary Z series")


def check_conjectures():
    M = 90
    N = 36
    r = [rueppel(i) for i in range(M)]
    g = [1] + r[:-1]  # 1 + x r(x)
    a8 = inv_series(g)  # 1 / (1 + x r(x))
    c = inv_series(r)  # 1 / r(x)

    # Step 2: H_m^(0)(1 + x r(x))
    for m in range(2, N + 1):
        val = hankel_det(g, m, 0)
        exp = ((-1) ** (1 + m * (m - 1) // 2 + runs_of_ones(m - 1))) * a037834(m - 1)
        assert val == exp, f"H_m^(0)(g) mismatch at m={m}: {val} vs {exp}"

    # Step 3: H_m^(3)(1 / r(x))
    for m in range(0, N):
        val = hankel_det(c, m, 3)
        exp = ((-1) ** (m + (m + 1) * (m + 2) // 2 + runs_of_ones(m + 1))) * a005811(m + 1)
        assert val == exp, f"H_m^(3)(1/r) mismatch at m={m}: {val} vs {exp}"

    # Step 4: H_m^(0)(1 + x a8(x))
    one_xa8 = [1] + a8[:-1]
    for m in range(1, N + 1):
        val = hankel_det(one_xa8, m, 0)
        exp = [2, 1, -2, -1][m % 4]
        assert val == exp, f"H_m^(0)(1+x*a8) mismatch at m={m}: {val} vs {exp}"

    # Conjecture 4: 1 +- x + x^2 r(x^2)
    for sgn in (-1, 1):
        a4 = [0] * M
        a4[0] = 1
        a4[1] = sgn
        for k in range((M - 2) // 2):
            a4[2 * k + 2] = r[k]
        assert hankel_det(a4, 1, 0) == 1
        for n in range(1, N):
            val = hankel_det(a4, n + 1, 0)
            exp = ((-1) ** (1 + n * (n + 1) // 2 + runs_of_ones(n))) * a037834(n)
            assert val == exp, f"Conj 4 (sgn={sgn}) mismatch at n={n}: {val} vs {exp}"

    # Conjecture 13: x + 1 / r(x^2)
    rx2 = [r[i // 2] if i % 2 == 0 else 0 for i in range(M)]
    a13 = inv_series(rx2)
    a13[1] += 1
    for n in range(0, N):
        val = hankel_det(a13, n + 1, 0)
        exp = ((-1) ** (n + (n + 1) * (n + 2) // 2 + runs_of_ones(n + 1))) * a005811(n + 1)
        assert val == exp, f"Conj 13 mismatch at n={n}: {val} vs {exp}"

    # Conjectures 15 & 16: 1 +- x + x^2 / (1 + x^2 r(x^2))
    denom15 = [0] * M
    denom15[0] = 1
    for k in range((M - 2) // 2):
        denom15[2 * k + 2] = r[k]
    inv15 = inv_series(denom15)
    for sgn in (-1, 1):
        a15 = [0] * M
        a15[0] = 1
        a15[1] = sgn
        for i in range(2, M):
            a15[i] = inv15[i - 2]
        assert hankel_det(a15, 1, 0) == 1
        for n in range(1, N):
            val = hankel_det(a15, n + 1, 0)
            exp = ((-1) ** (1 + n + (n - 1) * n // 2 + runs_of_ones(n - 1))) * a005811(n - 1)
            assert val == exp, f"Conj 15/16 (sgn={sgn}) mismatch at n={n}: {val} vs {exp}"

    print(f"[PASS 2] Exact Z formulas for H^(0)(1+xr), H^(3)(1/r), H^(0)(1+x*a8) verified for m <= {N}")
    print(f"[PASS 3] Exact signed Z formulas for Barry Conjectures 4, 13, 15, and 16 verified for n = 0..{N - 1}")


def check_lean():
    if not os.path.exists(LEAN_FILE):
        print("[SKIP 4] BarryRueppelRunsHankel.lean not created yet")
        return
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
    assert len(ax_matches) >= 12, f"Expected >=12 axiom reports, got {len(ax_matches)}"
    for m in ax_matches:
        used = {x.strip() for x in m.group(1).split(",") if x.strip()}
        assert used <= allowed, f"Disallowed axioms in: {m.group(0)}"
    print(f"[PASS 5] Standalone Lean 4.36.0 (-DwarningAsError=true) RC=0 & strict axioms verified ({len(ax_matches)} theorems)")


if __name__ == "__main__":
    check_universal_lemmas()
    check_conjectures()
    check_lean()
    print("ALL VERIFIER CHECKS PASSED!")
