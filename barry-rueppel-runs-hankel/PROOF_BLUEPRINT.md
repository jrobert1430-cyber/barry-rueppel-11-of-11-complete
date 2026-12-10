# Proof Blueprint — Paul Barry's Conjectures 4, 13, 15, and 16 (`arXiv:2107.00442`)

## Target Theorems (All Over Exact $\mathbb{Z}$, Stronger Exact Signed Laws!)

Let $r(x) = \sum_{k \ge 0} x^{2^k - 1} = \sum_{n \ge 0} r_n x^n \in \mathbb{Z}\llbracket x \rrbracket$ be the Rueppel series, $g(x) = 1 + x r(x)$, $a^{(8)}(x) = 1/g(x)$, and $c(x) = 1/r(x)$. Let $H_m^{(s)}(a) = \det(a_{i+j+s})_{0 \le i,j < m} \in \mathbb{Z}$ and $h_n(a) = H_{n+1}^{(0)}(a)$.

Let $\mathrm{runs}(n) = \mathrm{A005811}(n)$ be the number of maximal runs of identical bits in the binary representation of $n$ ($\mathrm{runs}(0) = 0$, $\mathrm{runs}(1) = 1$), let $\mathrm{trans}(n) = \mathrm{A037834}(n) = \max(0, \mathrm{runs}(n) - 1)$ be the number of bit transitions in binary $n$, and let $\mathrm{runs}_1(n)$ be the number of maximal runs of `1`s in binary $n$.

We prove **exact signed closed forms over $\mathbb{Z}$** settling all four of Barry's Conjectures 4, 13, 15, and 16 simultaneously:

1. **Conjecture 4 (`1 - x + x^2 r(x^2)`, and `1 + x + x^2 r(x^2)` too):** For all $n \ge 1$ (and $h_0 = 1$),
   $$h_n^{(4)} = H_{n+1}^{(0)}(1 + x r(x)) = (-1)^{1 + \frac{n(n+1)}{2} + \mathrm{runs}_1(n)} \cdot \mathrm{A037834}(n),$$
   hence $|h_n^{(4)}| = \mathrm{A037834}(n)$ for all $n \ge 1$.
2. **Conjecture 13 (`x + 1/r(x^2)`):** For all $n \ge 0$,
   $$h_n^{(13)} = H_n^{(3)}(1/r) = (-1)^{n + \frac{(n+1)(n+2)}{2} + \mathrm{runs}_1(n+1)} \cdot \mathrm{A005811}(n + 1),$$
   hence $|h_n^{(13)}| = \mathrm{A005811}(n + 1)$ for all $n \ge 0$.
3. **Conjectures 15 & 16 (`1 ± x + x^2 / (1 + x^2 r(x^2))`):** For all $n \ge 1$ (and $h_0 = 1$),
   $$h_n^{(15/16)} = (-1)^{1 + n + \frac{(n-1)n}{2} + \mathrm{runs}_1(n-1)} \cdot \mathrm{A005811}(n - 1),$$
   hence $|h_n^{(15/16)}| = \mathrm{A005811}(n - 1)$ for all $n \ge 1$ (independent of the sign of $\pm x$).

## 5-Step Elementary Proof Architecture Over $\mathbb{Z}$

Reuses the standalone exact $\mathbb{Z}$ Leibniz determinant engine, shift-0/shift-1 Toeplitz–Hankel inversion identities, and exact $H_m^{(0)}(r), H_m^{(1)}(r), H_m^{(2)}(r)$ evaluations (companion repo `barry-rueppel-exact-hankel`).

### Step 1 — Four Universal Exact $\mathbb{Z}$ Determinant Lemmas (`U1`–`U4`)

1. **Lemma U1 (Rank-1 Off-Diagonal Block Determinant):** For any $p \times p$ matrix $A$, $q \times q$ matrix $B$ ($p, q \ge 1$), and $s \in \mathbb{Z}$,
   $$\det\begin{pmatrix} A & s\, e_0 e_0^T \\ s\, e_0 e_0^T & B \end{pmatrix} = \det(A)\det(B) - s^2 \det(A^{(0,0)})\det(B^{(0,0)}),$$
   where $M^{(0,0)}$ deletes row $0$ and column $0$. *(Direct 15-line proof from Leibniz expansion: split permutations $\sigma$ by whether $\sigma(0) = p$; if $\sigma(0) \neq p$, column $p$ can only be hit by rows $\ge p$, forcing $\sigma$ to preserve $\{0..p-1\}$ and $\{p..p+q-1\}$; if $\sigma(0) = p$, the remaining $p-1$ rows in $\{1..p-1\}$ must map into $\{0..p-1\}$, leaving one column in $\{0..p-1\}$ for row $p$, which MUST be column $0$ since $M_{p,j}=0$ for $1 \le j < p$. Thus $\sigma(0) = p \iff \sigma(p) = 0$ on all nonzero terms, contributing $-s^2 \det(A^{(0,0)})\det(B^{(0,0)})$.)*
2. **Lemma U2 (Top-Left Entry Perturbation):** For any $m \times m$ matrix $A$ ($m \ge 1$) and $c \in \mathbb{Z}$,
   $$\det(A + c E_{0,0}) = \det(A) + c \det(A^{(0,0)}).$$
   *(Direct 10-line Leibniz split on $\sigma(0) = 0$ vs $\sigma(0) \neq 0$.)*
3. **Lemma U3 (Universal Shift-3 Toeplitz–Hankel Inversion):** For any formal inverse pair $(g, f)$ over $\mathbb{Z}$ with $g_0 = 1$ and $m \ge 0$,
   $$T_{m+2}(f) \cdot H_{m+2}^{(0)}(x g(x)) = \begin{pmatrix} J_2 & * \\ 0 & -H_m^{(3)}(f) \end{pmatrix} \cdot \operatorname{diag}\bigl(I_2, T_m(g)^T\bigr),$$
   where $J_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ ($\det = -1$). Taking determinants gives:
   $$H_m^{(3)}(f) = (-1)^{m+1} H_{m+2}^{(0)}(x g(x)) \qquad (\forall m \ge 0).$$
4. **Lemma U4 (Universal Bordered Inversion for $1 + x f(x)$):** For any formal inverse pair $(g, f)$ over $\mathbb{Z}$ with $g_0 = 1$ and $m \ge 2$,
   $$T_m(g) \cdot H_m^{(0)}(1 + x f(x)) \cdot \operatorname{diag}\bigl(1, T_{m-1}(g)^T\bigr) = M,$$
   where column $1$ of $M$ is $e_0$ and deleting row $0$ and column $1$ gives $\bigl[e_0 + g_{\ge 1} \mid -H_{(m-1)\times(m-2)}^{(2)}(g)\bigr]$. Expanding along column $1$ and using U2 on column $0$ yields:
   $$H_m^{(0)}(1 + x f(x)) = (-1)^{m-1}\Bigl(H_{m-1}^{(1)}(g) + H_{m-2}^{(3)}(g)\Bigr) \qquad (\forall m \ge 2).$$

### Step 2 — Exact Closed Form for $H_m^{(0)}(g) = H_m^{(0)}(1 + x r(x))$ and Conjecture 4

- Observe $g_{2k} = g_k$ and $g_{2k+1} = \delta_{k, 0}$ for all $k \ge 0$.
- Conjugating $H_m^{(0)}(g)$ by the even-first / odd-second permutation $\pi$ gives the exact U1 block matrix with $A = H_p^{(0)}(g)$, $B = H_q^{(0)}(r)$, $s = 1$ ($p = \lceil m/2 \rceil, q = \lfloor m/2 \rfloor$):
  $$H_m^{(0)}(g) = H_p^{(0)}(g)\, H_q^{(0)}(r) - H_{p-1}^{(1)}(r)\, H_{q-1}^{(2)}(r) \qquad (\forall m \ge 2).$$
- Strong induction on $m \ge 2$ (using the 4 mod-4 cases of $m$, the binary transition recurrence of $\mathrm{A037834}(m-1)$, and our proved closed forms for $H^{(0)}(r), H^{(1)}(r), H^{(2)}(r)$) yields:
  $$H_m^{(0)}(g) = (-1)^{1 + \frac{m(m-1)}{2} + \mathrm{runs}_1(m-1)} \cdot \mathrm{A037834}(m - 1) \qquad (\forall m \ge 2).$$
- **Conjecture 4:** For $A_4^{(\pm)}(x) = 1 \pm x + x^2 r(x^2)$, even-odd conjugation produces the EXACT same U1 block matrix with $s = \pm 1$ ($s^2 = 1$), so $H_{n+1}^{(0)}(A_4^{(\pm)}) = H_{n+1}^{(0)}(g)$ identically for every $n \in \mathbb{N}$!

### Step 3 — Exact Closed Form for $H_m^{(3)}(1/r)$ and Conjecture 13

- By U3 applied to $(r, c)$ ($c = 1/r$) and U2 applied to $x r(x) = g(x) - 1$:
  $$H_m^{(3)}(c) = (-1)^{m+1} H_{m+2}^{(0)}(x r(x)) = (-1)^{m+1}\Bigl(H_{m+2}^{(0)}(g) - H_{m+1}^{(1)}(r)\Bigr).$$
- Since $H_{m+2}^{(0)}(g) = (-1)^{1 + \frac{(m+1)(m+2)}{2} + \mathrm{runs}_1(m+1)} \mathrm{A037834}(m+1)$ and $-H_{m+1}^{(1)}(r) = (-1)^{1 + \frac{(m+1)(m+2)}{2} + \mathrm{runs}_1(m+1)}$, they share the **exact same sign**, and $\mathrm{A037834}(m+1) + 1 = \mathrm{A005811}(m+1)$! Thus for all $m \ge 0$:
  $$H_m^{(3)}(c) = (-1)^{m + \frac{(m+1)(m+2)}{2} + \mathrm{runs}_1(m+1)} \cdot \mathrm{A005811}(m + 1).$$
- **Conjecture 13:** For $n = 0$, $H_1^{(0)}(A_{13}) = 1$. For $n \ge 1$ and $A_{13}(x) = x + c(x^2)$, even-odd conjugation + U1 gives ($p = \lfloor n/2 \rfloor + 1, q = \lfloor (n+1)/2 \rfloor$):
  $$H_{n+1}^{(0)}(A_{13}) = H_p^{(0)}(c)\, H_q^{(1)}(c) - H_{p-1}^{(2)}(c)\, H_{q-1}^{(3)}(c).$$
  Substituting our closed forms for $H_p^{(0)}(c) = (-1)^{p-1} H_{p-1}^{(2)}(r)$, $H_q^{(1)}(c) = (-1)^q H_q^{(1)}(r)$, $H_{p-1}^{(2)}(c) = (-1)^{p-1} H_p^{(0)}(r)$, and $H_{q-1}^{(3)}(c)$ (Step 3) directly yields $h_n^{(13)} = (-1)^{n + \frac{(n+1)(n+2)}{2} + \mathrm{runs}_1(n+1)} \mathrm{A005811}(n+1)$ via the binary-run recurrence of $\mathrm{A005811}$ (ZERO induction needed!).

### Step 4 — Exact Closed Form for $H_m^{(0)}(1 + x a^{(8)}(x))$ and Conjectures 15 & 16

- By U4 applied to $(g, a^{(8)})$ ($g(x) = 1 + x r(x)$, so $H_{m-1}^{(1)}(g) = H_{m-1}^{(0)}(r)$ and $H_{m-2}^{(3)}(g) = H_{m-2}^{(2)}(r)$ for $m \ge 2$, with base $H_1^{(0)}(1 + x a^{(8)}) = 1$):
  $$H_m^{(0)}(1 + x a^{(8)}(x)) = (-1)^{m-1}\Bigl(H_{m-1}^{(0)}(r) + H_{m-2}^{(2)}(r)\Bigr) = \begin{cases} 1 & m \equiv 1 \pmod 4, \\ -2 & m \equiv 2 \pmod 4, \\ -1 & m \equiv 3 \pmod 4, \\ 2 & m \equiv 0 \pmod 4,\ m \ge 4. \end{cases}$$
- **Conjectures 15 & 16:** For $A_{15/16}^{(\pm)}(x) = 1 \pm x + x^2 a^{(8)}(x^2)$, even-odd conjugation + U1 gives ($p = \lfloor n/2 \rfloor + 1, q = \lfloor (n+1)/2 \rfloor$, $s = \pm 1 \implies s^2 = 1$):
  $$H_{n+1}^{(0)}(A_{15/16}^{(\pm)}) = H_p^{(0)}(1 + x a^{(8)})\, H_q^{(0)}(a^{(8)}) - H_{p-1}^{(1)}(a^{(8)})\, H_{q-1}^{(2)}(a^{(8)}).$$
  Every factor on the RHS is already in closed form:
  - $H_p^{(0)}(1 + x a^{(8)}) \in \{\pm 1, \pm 2\}$ (above),
  - $H_q^{(0)}(a^{(8)}) = (-1)^{q-1} H_{q-1}^{(1)}(r)$,
  - $H_{p-1}^{(1)}(a^{(8)}) = (-1)^{p-1} H_{p-1}^{(0)}(r)$,
  - $H_{q-1}^{(2)}(a^{(8)}) = (-1)^{q-1} H_q^{(0)}(g)$ (by shift-0 inversion in reverse + Step 2!).
  Pure mod-4 arithmetic immediately yields $h_n^{(15/16)} = (-1)^{1 + n + \frac{(n-1)n}{2} + \mathrm{runs}_1(n-1)} \mathrm{A005811}(n-1)$ for all $n \ge 1$! $\blacksquare$
