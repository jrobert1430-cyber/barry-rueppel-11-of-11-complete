#!/usr/bin/env python3
"""Zero-dependency verifier for Paul Barry's Conjecture 11 (arXiv:2107.00442)."""
from fractions import Fraction
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "BarryRueppelHankel.lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def check_static_hygiene() -> None:
    src = LEAN_FILE.read_text(encoding="utf-8")
    code = strip_lean_comments(src)
    forbidden = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\baxiom\b", "axiom"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bimplemented_by\b", "implemented_by"),
        (r"\bextern\b", "extern"),
        (r"\bunsafe\b", "unsafe"),
        (r"\bpartial\b", "partial"),
        (r"\bset_option\b", "set_option"),
        (r"^\s*import\b", "import"),
    ]
    for pat, label in forbidden:
        m = re.search(pat, code, flags=re.MULTILINE)
        assert m is None, f"Forbidden Lean construct '{label}' found in {LEAN_FILE.name}"
    print(f"[PASS 1] Static Lean hygiene clean ({len(src.splitlines())} lines, 0 imports/sorry/axiom/native_decide)")


def rueppel_sq_int(N: int) -> list[int]:
    r = [0] * N
    k = 0
    while 2 * ((1 << k) - 1) < N:
        r[2 * ((1 << k) - 1)] = 1
        k += 1
    return r


def invert_series_int(r: list[int]) -> list[int]:
    N = len(r)
    assert r[0] == 1
    inv = [0] * N
    inv[0] = 1
    for n in range(1, N):
        inv[n] = -sum(r[i] * inv[n - i] for i in range(1, n + 1))
    return inv


def barry_series_int(N: int) -> list[int]:
    r = rueppel_sq_int(N)
    inv = invert_series_int(r)
    a = [0] * N
    a[0] = 1
    if N > 1:
        a[1] = -1
    for n in range(2, N):
        a[n] = inv[n - 2]
    return a


def det_int_exact(M: list[list[int]]) -> int:
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    sign = 1
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), -1)
        if piv == -1:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / A[col][col]
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    det = Fraction(sign)
    for i in range(n):
        det *= A[i][i]
    assert det.denominator == 1
    return det.numerator


def build_L0_L1(N: int):
    L0 = [[0] * (N + 2) for _ in range(N + 2)]
    L1 = [[0] * (N + 2) for _ in range(N + 2)]
    L0[0][0] = 1
    L1[0][0] = 1
    for i in range(N):
        L0[i + 1][0] = L0[i][0] ^ L0[i][1]
        L1[i + 1][0] = L1[i][1]
        for j in range(1, N + 1):
            L0[i + 1][j] = L0[i][j - 1] ^ L0[i][j + 1]
            L1[i + 1][j] = L1[i][j - 1] ^ L1[i][j + 1]
    return L0, L1


def matmul_f2(A, B):
    n = len(A)
    return [[sum(A[i][k] & B[k][j] for k in range(n)) & 1 for j in range(n)] for i in range(n)]


def transpose(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def check_lean_compile() -> None:
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0")
    res = subprocess.run(
        ["lean", "-DwarningAsError=true", str(LEAN_FILE)],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, f"Lean compile failed (rc={res.returncode}):\n{res.stdout}\n{res.stderr}"
    out = res.stdout + "\n" + res.stderr
    expected_thms = [
        "BarryRueppelHankel.barry_conjecture_11",
        "BarryRueppelHankel.barry_conjecture_11_general",
    ]
    for thm in expected_thms:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
        assert m is not None, f"Missing #print axioms output for {thm}:\n{out}"
        axs = {x.strip() for x in m.group(1).split(",") if x.strip()}
        assert axs <= ALLOWED_AXIOMS, f"Disallowed axioms for {thm}: {axs - ALLOWED_AXIOMS}"
    print(f"[PASS 5] Standalone Lean 4.36.0 (-DwarningAsError=true) RC=0 & strict axioms verified ({len(expected_thms)}/{len(expected_thms)})")


def main() -> None:
    check_static_hygiene()

    # 2. Exact integer series vs mod-2 closed form (up to degree 512)
    M = 512
    a_int = barry_series_int(M)
    R = [1 if ((m + 1) & m) == 0 else 0 for m in range(M)]
    for m in range(M):
        if m == 0 or m == 1:
            exp = 1
        elif m % 2 == 1:
            exp = 0
        else:
            k = m // 2
            exp = 1 if k == 1 else R[k - 2]
        assert (a_int[m] & 1) == exp, f"mod2 coeff mismatch at {m}"
    print(f"[PASS 2] Exact integer barrySeries mod 2 matches x + B(x^2) for m = 0..{M-1}")

    # 3. Exact integer Hankel determinants vs Conjecture 11 for n = 0..39
    h_ints = []
    for n in range(40):
        H = [[a_int[i + j] for j in range(n + 1)] for i in range(n + 1)]
        d = det_int_exact(H)
        h_ints.append(d)
        exp = 0 if (n % 8 == 1 or n % 8 == 6) else 1
        assert (d & 1) == exp, f"exact det mismatch at n={n}: det={d}"
    print(f"[PASS 3] Exact Z Hankel determinants h_0..h_39 match mod 2 (first 16: {h_ints[:16]})")

    # 4. Exact F_2 congruences P H_n P^T = L C L^T and U C U^T = D_{p,q} for n = 1..50
    L0, L1 = build_L0_L1(60)
    for n in range(1, 51):
        p = n // 2 + 1
        q = (n + 1) // 2
        sz = n + 1
        perm = [2 * u for u in range(p)] + [2 * v + 1 for v in range(q)]
        PHP = [[a_int[perm[i] + perm[j]] & 1 for j in range(sz)] for i in range(sz)]
        L = [[0] * sz for _ in range(sz)]
        L[0][0] = 1
        for i in range(p - 1):
            for j in range(p - 1):
                L[1 + i][1 + j] = L0[i][j]
        L[p][p] = 1
        for i in range(q - 1):
            for j in range(q - 1):
                L[p + 1 + i][p + 1 + j] = L1[i][j]
        C = [[0] * sz for _ in range(sz)]
        C[0][0] = 1
        C[0][p] = 1
        C[p][0] = 1
        C[p][p] = 1
        for i in range(p - 1):
            C[1 + i][1 + i] = 1
            if i % 2 == 0:
                C[0][1 + i] = 1
                C[1 + i][0] = 1
        for j in range(q - 1):
            C[p + 1 + j][p + 1 + j] = 1
            C[p][p + 1 + j] = 1
            C[p + 1 + j][p] = 1
        assert matmul_f2(matmul_f2(L, C), transpose(L)) == PHP, f"L C L^T failed at n={n}"
        U = [[1 if i == j else 0 for j in range(sz)] for i in range(sz)]
        for i in range(p - 1):
            if i % 2 == 0:
                U[0][1 + i] = 1
        for j in range(q - 1):
            U[p][p + 1 + j] = 1
        D = matmul_f2(matmul_f2(U, C), transpose(U))
        alpha = 1 if (p % 4 in (0, 1)) else 0
        beta = q & 1
        for i in range(sz):
            for j in range(sz):
                if i == 0 and j == 0:
                    exp = alpha
                elif i == p and j == p:
                    exp = beta
                elif (i == 0 and j == p) or (i == p and j == 0):
                    exp = 1
                elif i == j:
                    exp = 1
                else:
                    exp = 0
                assert D[i][j] == exp, f"U C U^T != D at n={n} ({i},{j})"
        det_pred = (alpha & beta) ^ 1
        assert det_pred == (0 if (n % 8 in (1, 6)) else 1)
    print("[PASS 4] Exact F_2 congruences P H_n P^T = L C L^T and U C U^T = D_{p,q} verified for n = 1..50!")

    check_lean_compile()
    print("ALL 5/5 CHECKS PASSED!")


if __name__ == "__main__":
    main()
