# Proof Blueprint — Paul Barry's Conjecture 11 (`arXiv:2107.00442`, PR `#10092`)

## Target Statement
Let $r(x^2) = \sum_{k \ge 0} x^{2(2^k - 1)} \in \mathbb{Z}\llbracket x \rrbracket$, and let
$$A(x) = 1 - x + \frac{x^2}{r(x^2)} = \sum_{m \ge 0} a_m x^m \in \mathbb{Z}\llbracket x \rrbracket.$$
Let $h_n = \det\big(a_{i+j}\big)_{0 \le i,j \le n} \in \mathbb{Z}$ be the Hankel transform of $(a_m)_{m \ge 0}$.

**Theorem (`arXiv:2107.00442`, Conjecture 11):** For every $n \in \mathbb{N}$,
$$h_n \equiv \begin{cases} 0 \pmod 2 & \text{if } n \equiv 1 \text{ or } 6 \pmod 8, \\ 1 \pmod 2 & \text{otherwise.} \end{cases}$$

---

## Complete Elementary 6-Step Proof (Zero Mathlib / Pure `Init` Lean 4.36.0 Ready)

### Step 1 — Mod-2 Inversion of $r(x^2)$
Define $R : \mathbb{N} \to \mathbb{F}_2$ by $R(m) = 1 \iff \exists k \in \mathbb{N},\, m = 2^k - 1$.
In $\mathbb{F}_2\llbracket x \rrbracket$, the coefficients of $r(x^2)$ are $r_2(2m) = R(m)$ and $r_2(2m+1) = 0$.
Consider $g(x) = 1 + x^2 r(x^2) \in \mathbb{F}_2\llbracket x \rrbracket$ (coefficients $g(0)=1$, $g(2m+2) = R(m)$, $g(2m+1)=0$).
Then:
$$r(x^2) \cdot g(x) = r(x^2) + x^2 r(x^2)^2 = r(x^2) + x^2 r(x^4) = 1 \pmod 2$$
because in $\mathbb{F}_2$:
- $\sum_{i+j=2m} r_2(i) r_2(j) = r_2(m)$ (off-diagonal pairs $(i,j)$ and $(j,i)$ cancel mod 2, leaving $i=j=m$), and
- for $m \ge 1$, $r_2(2m) \oplus r_2(m-1) = R(m) \oplus R((m-1)/2)\mathbf{1}_{2 \nmid m} = 0$ since $m = 2^k - 1 \iff m$ is odd and $(m-1)/2 = 2^{k-1} - 1$!
By uniqueness of power-series inverse (strong induction on $m$), the exact integer inverse $c_m$ of $r(x^2)$ satisfies $c_m \equiv g(m) \pmod 2$ for all $m \in \mathbb{N}$.
Hence $a_m \bmod 2$ is:
- $a_0 \equiv 1$, $a_1 \equiv 1$, $a_{2m+1} \equiv 0$ for all $m \ge 1$,
- $a_{2m} \equiv b_m$ where $b_0 = 1$, $b_1 = 1$, $b_{m+2} = R(m)$.

### Step 2 — Reflected-Pascal Triangles $L_0, L_1$ Over $\mathbb{F}_2$
Define $L_0, L_1 : \mathbb{N} \to \mathbb{N} \to \mathbb{F}_2$ by 1-line recurrences:
- $L_0(0, 0) = 1$, $L_0(0, j+1) = 0$,
  $L_0(i+1, 0) = L_0(i, 0) \oplus L_0(i, 1)$,
  $L_0(i+1, j+1) = L_0(i, j) \oplus L_0(i, j+2)$.
- $L_1(0, 0) = 1$, $L_1(0, j+1) = 0$,
  $L_1(i+1, 0) = L_1(i, 1)$,
  $L_1(i+1, j+1) = L_1(i, j) \oplus L_1(i, j+2)$.

Immediate structural facts (all by simple induction on $i$):
1. **Unit lower-triangular:** $L_0(i, i) = L_1(i, i) = 1$, and $L_0(i, j) = L_1(i, j) = 0$ for all $j > i$.
2. **Doubling identities (exact 2-step induction on $n$):**
   - $L_1(2n+1, 2k) = 0$, $L_1(2n, 2k+1) = 0$, $L_1(2n+1, 2k+1) = L_1(n, k)$,
     $L_1(2n+2, 2k) = (\mathbf{1}_{k \ge 1} L_1(n, k-1)) \oplus L_1(n, k)$.
     In particular $L_1(2n+1, 0) = 0$ and $L_1(2n+2, 0) = L_1(n, 0)$, so **$L_1(m, 0) = R(m+1)$** for all $m$.
   - $L_0(2n+1, 2k) = L_0(2n+1, 2k+1) = L_0(n, k)$,
     $L_0(2n+2, 0) = 0$, $L_0(2n+2, 2k) = L_0(n, k-1) \oplus L_0(n, k)$ ($k \ge 1$),
     $L_0(2n+2, 2k+1) = L_0(n, k) \oplus L_0(n, k+1)$.
     In particular $L_0(2n+1, 0) = L_0(n, 0)$ and $L_0(2n+2, 0) = 0$, so **$L_0(m, 0) = R(m)$** for all $m$.
3. **Hankel Gram identities (3-line reindexing induction on $i$):**
   $$\bigoplus_{k=0}^{\min(i,j)} L_0(i, k) L_0(j, k) = L_0(i+j, 0) = R(i+j), \qquad \bigoplus_{k=0}^{\min(i,j)} L_1(i, k) L_1(j, k) = L_1(i+j, 0) = R(i+j+1).$$
4. **One-line telescoping vector identities:**
   - Let $w(k) = \mathbf{1}_{2 \mid k}$ (`1, 0, 1, 0, ...`). Then $\bigoplus_{k=0}^i L_0(i, k) w(k) = b_{i+1}$ (since at $i=0$ it is $1=b_1$, and for $i+1$: $(L_0(i,0)\oplus L_0(i,1)) \oplus \bigoplus_{m \ge 1}(L_0(i,2m-1)\oplus L_0(i,2m+1)) = L_0(i,0) = R(i) = b_{i+2}$!).
   - Let $v(k) = 1$ (`1, 1, 1, 1, ...`). Then $\bigoplus_{k=0}^i L_1(i, k) v(k) = R(i)$ (since at $i=0$ it is $1=R(0)$, and for $i+1$: $L_1(i,1) \oplus \bigoplus_{k \ge 0}(L_1(i,k)\oplus L_1(i,k+2)) = L_1(i,0) = R(i+1)$!).

### Step 3 — Exact Congruence Factorization of the Full $(n+1)\times(n+1)$ Hankel Matrix
Let $p = \lfloor n/2 \rfloor + 1$ and $q = \lfloor (n+1)/2 \rfloor$ ($p + q = n + 1$). For $n = 0$, $H_0 = (1)$ has $\det = 1$.
For $n \ge 1$ ($p \ge 1, q \ge 1$), conjugate $H_n \bmod 2$ by the even-first / odd-second permutation $\pi$ (`0,2,...,2(p-1), 1,3,...,2q-1`):
$$P H_n P^T = \begin{pmatrix} M & E_{00} \\ E_{00}^T & N \end{pmatrix}$$
where $E_{00}$ has a single `1` at $(0, 0)$ (since $a_{2(u+v)+1} \equiv \mathbf{1}_{u=0 \land v=0}$).
Define the unit lower-triangular block matrix $\mathcal{L} = \operatorname{diag}(1, L_0^{(p-1)}, 1, L_1^{(q-1)})$ (size $(n+1)\times(n+1)$).
By Step 2 (items 3 & 4) and the fact that row/col $0$ and $p$ of $\mathcal{L}$ are standard basis vectors $e_0, e_p$:
$$P H_n P^T = \mathcal{L} \, C_{p,q} \, \mathcal{L}^T, \qquad C_{p,q} = \begin{pmatrix} 1 & w^T & 1 & 0 \\ w & I_{p-1} & 0 & 0 \\ 1 & 0 & 1 & v^T \\ 0 & 0 & v & I_{q-1} \end{pmatrix}.$$

### Step 4 — Explicit Arrowhead-to-$2\times 2$ Reduction
Define the unit upper-triangular matrix $\mathcal{U}$ that clears $w$ from row $0$ and $v$ from row $p$ (i.e. $\mathcal{U} = I + e_0 \tilde{w}^T + e_p \tilde{v}^T$):
$$\mathcal{U} \, C_{p,q} \, \mathcal{U}^T = D_{p,q} := \begin{pmatrix} \alpha_p & 0 & 1 & 0 \\ 0 & I_{p-1} & 0 & 0 \\ 1 & 0 & \beta_q & 0 \\ 0 & 0 & 0 & I_{q-1} \end{pmatrix},$$
where:
- $\alpha_p = 1 \oplus \bigoplus_{j=0}^{p-2} w(j) = \mathbf{1}_{p \bmod 4 \in \{0, 1\}}$,
- $\beta_q = 1 \oplus \bigoplus_{j=0}^{q-2} v(j) = \mathbf{1}_{q \bmod 2 = 1}$.

### Step 5 — Determinant Over $\mathbb{F}_2$
- Since $\det_{\mathbb{Z}}(M) \bmod 2 = \det_{\mathbb{F}_2}(M \bmod 2)$ (every permutation sign $\pm 1 \equiv 1 \pmod 2$),
- $\det_{\mathbb{F}_2}(P H_n P^T) = \det_{\mathbb{F}_2}(H_n)$ (conjugation bijection on $S_{n+1}$),
- Both $\mathcal{L}$ (unit lower-triangular) and $\mathcal{U}$ (unit upper-triangular) are products of elementary row/col addition steps (or use $\det_{\mathbb{F}_2}(AB) = \det_{\mathbb{F}_2}(A)\det_{\mathbb{F}_2}(B)$ + $\det_{\mathbb{F}_2}(\text{unit triangular}) = 1$), so:
  $$\det_{\mathbb{F}_2}(H_n) = \det_{\mathbb{F}_2}(D_{p,q}) = (\alpha_p \land \beta_q) \oplus 1.$$
  (Only TWO permutations of $S_{n+1}$ have nonzero product in $D_{p,q}$: the identity $\mathrm{id}$ giving $\alpha_p \land \beta_q$, and the single transposition $(0\;p)$ giving $1 \land 1 = 1$!)

### Step 6 — Modulo-8 Case Check
For every $n \ge 1$ with $p = \lfloor n/2 \rfloor + 1$, $q = \lfloor (n+1)/2 \rfloor$:
- $\alpha_p \land \beta_q = 1 \iff (p \bmod 4 \in \{0, 1\}) \land (q \bmod 2 = 1) \iff n \bmod 8 \in \{1, 6\}$!
- Hence $\det_{\mathbb{F}_2}(H_n) = (\alpha_p \land \beta_q) \oplus 1 = \mathbf{1}_{n \bmod 8 \notin \{1, 6\}}$. Q.E.D.
