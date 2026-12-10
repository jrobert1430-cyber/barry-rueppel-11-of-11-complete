# Proof Blueprint — Exact $\mathbb{Z}$ Hankel Transforms of Generalized Rueppel Sequences
## Paul Barry's Conjectures 8, 10, and 23 (`arXiv:2107.00442`)

### Target Statements
Let $r(x) = \sum_{k \ge 0} x^{2^k - 1} = \sum_{n \ge 0} r_n x^n \in \mathbb{Z}\llbracket x \rrbracket$ be the Rueppel sequence (`r_n = 1` iff `∃ k, n = 2^k - 1`, else `0`).
For any integer sequence $(a_m)_{m \ge 0}$, let $H_m^{(s)}(a) := \det\big(a_{i+j+s}\big)_{0 \le i,j < m} \in \mathbb{Z}$ be the $m \times m$ shift-$s$ Hankel determinant (so the standard Hankel transform is $h_n(a) = H_{n+1}^{(0)}(a)$).
Let $\mathrm{runs}_1(n)$ denote the number of maximal blocks (runs) of `1`s in the binary representation of $n$, and let $\mathrm{A268411}(n) := \mathrm{runs}_1(n) \bmod 2 \in \{0, 1\}$.

We prove **three exact $\mathbb{Z}$-valued conjectures** from Paul Barry, *"Conjectures and results on some generalized Rueppel sequences"* (`arXiv:2107.00442`):

1. **Conjecture 8 (and exact sign law, OEIS A339422):** For $A_8(x) = \frac{1}{1 + x r(x)} = \sum_{m \ge 0} a_m^{(8)} x^m$, its Hankel transform $h_n^{(8)} = H_{n+1}^{(0)}(a^{(8)})$ satisfies for all $n \in \mathbb{N}$:
   $$h_n^{(8)} = (-1)^{\binom{n}{2} + \mathrm{runs}_1(n)}, \qquad \frac{(-1)^{\binom{n}{2}} - h_n^{(8)}}{2} = (-1)^{\binom{n}{2}} \cdot \mathrm{A268411}(n), \qquad \left|\frac{(-1)^{\binom{n}{2}} - h_n^{(8)}}{2}\right| = \mathrm{A268411}(n).$$
2. **Conjecture 10:** For $A_{10}(x) = 1 - \frac{x}{r(x^2)} = \sum_{m \ge 0} a_m^{(10)} x^m$, its Hankel transform $h_n^{(10)} = H_{n+1}^{(0)}(a^{(10)})$ is purely periodic of period $4$:
   $$h_n^{(10)} = \begin{cases} 1 & n \equiv 0 \pmod 4, \\ -1 & n \equiv 1, 2 \pmod 4, \\ 0 & n \equiv 3 \pmod 4. \end{cases}$$
3. **Conjecture 23:** Letting $h_n = H_{n+1}^{(0)}(r)$ and $H_n = H_{n+1}^{(1)}(r)$, for all $n \in \mathbb{N}$:
   $$\frac{1 + (-1)^n h_n H_n}{2} = \mathrm{A268411}(n + 1).$$

---

## Complete Elementary 4-Step Proof Over $\mathbb{Z}$ (Zero Mathlib / Pure `Init` Lean 4.36.0 Ready)

### Step 1 — Elementary Block & Unit-Triangular Determinant Lemmas Over $\mathbb{Z}$
From the exact Leibniz expansion `detInt M = ∑_{σ ∈ S_n} permSign σ * ∏_i M(i, σ(i))`:
- **Sign homomorphism:** `invCount (σ ∘ swap a b)` flips parity (for `a < b`: pair `{a,b}` flips; pairs outside `{a,b}` swap or stay fixed; for `a < k < b`, `(σ(a) > σ(k)) + (σ(k) > σ(b)) ≡ (σ(b) > σ(k)) + (σ(k) > σ(a)) (mod 2)` since `(x > y) + (y > x) = 1`). Every permutation decomposes into transpositions, hence `permSign (σ ∘ τ) = permSign σ * permSign τ` and `permSign σ⁻¹ = permSign σ`.
- **Invariances:** `detInt Mᵀ = detInt M`, `detInt (P M Pᵀ) = detInt M`, `detInt (-M) = (-1)^n detInt M`, row-addition invariance `detInt_rowAdd`, hence `detInt (L M) = detInt M` (unit lower-triangular `L`) and `detInt (M U) = detInt M` (unit upper-triangular `U`).
- **Four zero-block formulas (direct Leibniz support restriction):**
  1. **Block-diagonal:** $\det \begin{pmatrix} A & 0 \\ 0 & B \end{pmatrix} = \det(A)\det(B)$.
  2. **Even block anti-diagonal (with arbitrary top-left $C$):** For $A, B, C \in \mathbb{Z}^{k \times k}$,
     $$\det \begin{pmatrix} C & A \\ B & 0 \end{pmatrix} = (-1)^k \det(A)\det(B).$$
     *(Every nonzero $\sigma$ maps $\{k..2k-1\}$ bijectively onto $\{0..k-1\}$, forcing $\{0..k-1\} \to \{k..2k-1\}$ with $k^2 \equiv k \pmod 2$ cross-inversions; $C$ is never accessed.)*
  3. **Odd bordered block anti-diagonal:** For $A, B \in \mathbb{Z}^{k \times k}$ and arbitrary $u, v \in \mathbb{Z}^k$,
     $$\det \begin{pmatrix} 1 & 0 & u^T \\ 0 & 0_{k \times k} & A \\ v & B & 0_{k \times k} \end{pmatrix} = (-1)^k \det(A)\det(B).$$
     *(Every nonzero $\sigma$ maps $\{1..k\} \to \{k+1..2k\}$ bijectively, forces $\sigma(0) = 0$, and maps $\{k+1..2k\} \to \{1..k\}$ bijectively; neither $u$ nor $v$ is accessed.)*
  4. **Odd rectangular zero:** If $M \in \mathbb{Z}^{(2k+1) \times (2k+1)}$ has $M_{i,j} = 0$ for all $i, j \le k$, then $\det(M) = 0$ (pigeonhole: $k+1$ indices cannot inject into $k$ indices).

### Step 2 — Universal Toeplitz–Hankel Power-Series Inversion Identities Over $\mathbb{Z}$
Let $g, f : \mathbb{N} \to \mathbb{Z}$ satisfy $g_0 = 1$ and $\sum_{r=0}^n g_r f_{n-r} = \delta_{n, 0}$. Let $T_m(g)_{i,k} = \mathbf{1}_{k \le i}\, g_{i-k}$ (unit lower-triangular Toeplitz).
For all $0 \le i, j < m$:
- **Shift-0 identity ($m \ge 1$):**
  $$\big(T_m(g)\, H_m^{(0)}(f)\big)_{i, j} = \delta_{i+j,0} - \sum_{s=0}^{j-1} g_{i+1+s} f_{j-1-s} \implies T_m(g)\, H_m^{(0)}(f) = \begin{pmatrix} 1 & -v^T \\ 0 & -H_{m-1}^{(2)}(g) \end{pmatrix} \begin{pmatrix} 1 & 0 \\ 0 & T_{m-1}(f)^T \end{pmatrix}.$$
  Taking determinants:
  $$\det H_m^{(0)}(f) = (-1)^{m-1} \det H_{m-1}^{(2)}(g) \qquad (\forall m \ge 1).$$
- **Shift-1 identity ($m \ge 0$):**
  $$\big(T_m(g)\, H_m^{(1)}(f)\big)_{i, j} = -\sum_{s=0}^j g_{i+1+s} f_{j-s} = -\big(H_m^{(1)}(g)\, T_m(f)^T\big)_{i, j}.$$
  Taking determinants:
  $$\det H_m^{(1)}(f) = (-1)^m \det H_m^{(1)}(g) \qquad (\forall m \ge 0).$$

### Step 3 — Exact Self-Similar Evaluation of $H_m^{(0)}(r)$, $H_m^{(1)}(r)$, $H_m^{(2)}(r)$ Over $\mathbb{Z}$
Because $r(2u) = \delta_{u,0}$ and $r(2u+1) = r(u)$, conjugating by the even-first / odd-second permutation $\pi$ gives exact block decompositions over $\mathbb{Z}$:
- $H_{2k}^{(0)}(r) = (-1)^k \big(H_k^{(0)}(r)\big)^2$, $\quad H_{2k+1}^{(0)}(r) = (-1)^k \big(H_k^{(1)}(r)\big)^2$,
- $H_m^{(1)}(r) = H_{\lceil m/2 \rceil}^{(0)}(r) \cdot H_{\lfloor m/2 \rfloor}^{(1)}(r)$,
- $H_{2k}^{(2)}(r) = (-1)^k \big(H_k^{(1)}(r)\big)^2$, $\quad H_{2k+1}^{(2)}(r) = 0$.

Joint strong induction on $m$ yields for **every** $m \in \mathbb{N}$:
1. $H_m^{(0)}(r) = (-1)^{\lfloor m/2 \rfloor} \in \{-1, +1\}$,
2. $H_m^{(1)}(r) = (-1)^{\frac{m(m+1)}{2} + \mathrm{runs}_1(m)} \in \{-1, +1\}$ (via the exact mod-4 parity identity $\lfloor \lceil m/2 \rceil / 2 \rfloor \equiv \big(\frac{m(m+1)}{2} + \mathrm{runs}_1(m)\big) - \big(\frac{\lfloor m/2 \rfloor (\lfloor m/2 \rfloor + 1)}{2} + \mathrm{runs}_1(\lfloor m/2 \rfloor)\big) \pmod 2$),
3. $H_m^{(2)}(r) = \begin{cases} (-1)^{m/2} & 2 \mid m, \\ 0 & 2 \nmid m. \end{cases}$

### Step 4 — Instant Corollaries Proving Conjectures 8, 10, and 23
- **Conjecture 8:** Take $g(x) = 1 + x r(x)$ ($g_0 = 1, g_{k+1} = r_k$, so $H_n^{(2)}(g) = H_n^{(1)}(r)$). By Step 2 + Step 3:
  $$h_n^{(8)} = H_{n+1}^{(0)}(1/g) = (-1)^n H_n^{(1)}(r) = (-1)^{n + \frac{n(n+1)}{2} + \mathrm{runs}_1(n)} = (-1)^{\binom{n}{2} + \mathrm{runs}_1(n)}.$$
- **Conjecture 10:** Let $c = 1/r$. For $A_{10}(x) = 1 - x c(x^2)$, conjugating $H_{n+1}^{(0)}(a^{(10)})$ by the even-first / odd-second permutation $\pi$ gives:
  - $n = 2m - 1$ ($n+1 = 2m$): $h_{2m-1}^{(10)} = (-1)^m \big(H_m^{(0)}(c)\big)^2 = (-1)^m \big((-1)^{m-1} H_{m-1}^{(2)}(r)\big)^2 = \begin{cases} -1 & 2 \nmid m\ (n \equiv 1 \bmod 4), \\ 0 & 2 \mid m\ (n \equiv 3 \bmod 4). \end{cases}$
  - $n = 2m$ ($n+1 = 2m+1$): $h_{2m}^{(10)} = (-1)^m \big(H_m^{(1)}(c)\big)^2 = (-1)^m \big((-1)^m H_m^{(1)}(r)\big)^2 = (-1)^m = \begin{cases} 1 & 2 \mid m\ (n \equiv 0 \bmod 4), \\ -1 & 2 \nmid m\ (n \equiv 2 \bmod 4). \end{cases}$
- **Conjecture 23:** For $m = n + 1 \ge 1$, $(m-1) + \lfloor m/2 \rfloor + \frac{m(m+1)}{2} \equiv 1 \pmod 2$ identically, so
  $$(-1)^n H_{n+1}^{(0)}(r) H_{n+1}^{(1)}(r) = -(-1)^{\mathrm{runs}_1(n+1)} \implies \frac{1 + (-1)^n H_{n+1}^{(0)}(r) H_{n+1}^{(1)}(r)}{2} = \mathrm{runs}_1(n+1) \bmod 2 = \mathrm{A268411}(n+1). \quad \blacksquare$$
