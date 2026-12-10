# Proof Blueprint — Final Trio of Paul Barry's `arXiv:2107.00442`: Conjectures 17, 18, and 22

Together with `barry-rueppel-hankel` (Conj 11), `barry-rueppel-exact-hankel` (Conj 8, 10, 23), and `barry-rueppel-runs-hankel` (Conj 4, 13, 15, 16), this final trio settles **11 / 11 (100%)** of the conjectures in Paul Barry, *"Conjectures and results on some generalized Rueppel sequences"* (`arXiv:2107.00442`), entirely over exact $\mathbb{Z}$ (`Init`-only Lean 4.36.0, zero Mathlib).

---

## 1. Conjecture 17 — Exact Signed Formula & $\sqrt{|h_{2n}|} = \mathrm{A088748}(n) = 1 + \mathrm{A005811}(n)$

**Generating Function & Typo Note:** Barry's sequence (`arXiv:2107.00442`, p. 9) begins `1, 1, 0, 2, 0, 3, 0, 6, 0, 10, 0, 18, 0, 31, 0, 56, 0, 98, 0, 174, 0, ...`, which is
$$A_{17}(x) = 1 + \frac{x r(x^2)}{1 - x^2 r(x^2)} = \frac{1 + (x - x^2) r(x^2)}{1 - x^2 r(x^2)}.$$
*(Note: Barry's displayed numerator `1 - (x^2 - x) r(x^2) (x - x^2)` has a duplicate `(x - x^2)` typographical error; his coefficient sequence and Hankel transform `1, -1, -4, 1, 9, -1, -4, 1, 9, -1, -16, ...` are identically those of $A_{17}(x)$.)*

**Exact Algebraic Proof (3 Steps, Zero Divisions):**
1. **Even-Odd Bipartite Collapse:** Notice $(A_{17})_0 = 1$, $(A_{17})_{2k} = 0$ for all $k \ge 1$, and $(A_{17})_{2k+1} = b_k$ where $b_k = [x^{k+1}]\frac{1}{1 - x r(x)}$.
   After even-odd conjugation, $H_m^{(0)}(A_{17}) = \begin{pmatrix} E_{0,0} & C \\ C^T & 0 \end{pmatrix}$ where $C$ is $p \times q$ ($p = \lceil m/2 \rceil, q = \lfloor m/2 \rfloor$) with $C_{i,j} = b_{i+j}$.
   By **U2** (top-left entry perturbation) + the bipartite determinant identity $\det\begin{pmatrix}0 & M \\ M^T & 0\end{pmatrix} = (-1)^n (\det M)^2$ (and `0` for rectangular $M$):
   - $H_{2n}^{(0)}(A_{17}) = (-1)^n \bigl(H_n^{(0)}(b)\bigr)^2$,
   - $H_{2n+1}^{(0)}(A_{17}) = (-1)^n \bigl(H_n^{(1)}(b)\bigr)^2$.
2. **Inversion Bridge to $g^-(x) = 1 - x r(x)$:** Let $f^-(x) = 1 / g^-(x)$. Since $b_k = f^-_{k+1}$, our existing shift-1 and shift-0 Toeplitz–Hankel inversion lemmas yield:
   - $H_n^{(0)}(b) = H_n^{(1)}(f^-) = (-1)^n H_n^{(1)}(g^-) = (-1)^n H_n^{(0)}(-r) = H_n^{(0)}(r) = \pm 1 \implies h_{2n-1}^{(17)} = (-1)^n$,
   - $H_n^{(1)}(b) = H_n^{(2)}(f^-) = (-1)^n H_{n+1}^{(0)}(g^-)$.
3. **Exact Signed Closed Form for $H_m^{(0)}(g^-)$:** Because $g^-_{2k} = g^-_k$ and $g^-_{2k+1} = -\delta_{k,0}$, even-odd conjugation + **U1** gives:
   $$H_m^{(0)}(g^-) = (-1)^q H_p^{(0)}(g^-) H_q^{(0)}(r) - (-1)^{p+q-2} H_{p-1}^{(1)}(r) H_{q-1}^{(2)}(r).$$
   Strong induction on $m \bmod 4$ yields the exact signed law (for all $n \ge 0$):
   $$H_{n+1}^{(0)}(g^-) = (-1)^{n + \frac{n(n+1)}{2} + \mathrm{runs}_1(n)} \cdot \bigl(1 + \mathrm{A005811}(n)\bigr) = \pm \mathrm{A088748}(n),$$
   hence for every $n \ge 0$:
   $$h_{2n}^{(17)} = (-1)^n \bigl(1 + \mathrm{A005811}(n)\bigr)^2, \qquad h_{2n-1}^{(17)} = (-1)^n \ (n \ge 1), \qquad \sqrt{|h_{2n}^{(17)}|} = 1 + \mathrm{A005811}(n) = \mathrm{A088748}(n).$$
   *(We also prove directly in Lean that `1 + a005811 n` satisfies OEIS `A088748`'s defining mirror-and-increment recurrence `a(2^k + j) = a(2^k - 1 - j) + 1` for $0 \le j < 2^k$!)*

---

## 2. Conjecture 18 — Generalized Rueppel Stieltjes Continued Fraction $s_{b,c}(n)$

Let $r_{b,c}(x) = 1 + c x + b(x^3 + x^7 + x^{15} + \cdots)$ over $\mathbb{Z}$ (with $b \ne 0, c \ne 0$). By Heilermann / Wall's theorem (Barry Appendix, p. 15), the Stieltjes continued fraction parameters are determined by $H_m^{(0)}(r_{b,c})$ and $H_m^{(1)}(r_{b,c})$ via:
$$s_{2k} \cdot H_k^{(1)} H_{k+1}^{(0)} = H_{k+1}^{(1)} H_k^{(0)}, \qquad s_{2k+1} \cdot H_{k+1}^{(0)} H_{k+1}^{(1)} = H_{k+2}^{(0)} H_k^{(1)}$$
(expressed division-free over $\mathbb{Z}$!).

**Exact Closed Forms Over $\mathbb{Z}[b,c]$ (10-Line Proof):**
1. **Auxiliary Block Determinant $\det(C_p)$:** Let $C_p = b H_p^{(0)}(r) + (c - b) E_{0,0}$. By **U2** + multilinearity + our already-proved $H_p^{(0)}(r), H_{p-1}^{(2)}(r)$:
   $$\det(C_p) = b^p H_p^{(0)}(r) + (c - b) b^{p-1} H_{p-1}^{(2)}(r) = \begin{cases} (-1)^{p/2} b^p & 2 \mid p, \\ (-1)^{(p-1)/2} c b^{p-1} & 2 \nmid p. \end{cases}$$
2. **Exact $H_m^{(0)}(r_{b,c})$:** Since $(r_{b,c})_0 = 1$, $(r_{b,c})_{2k} = 0$ ($k \ge 1$), even-odd conjugation gives $\begin{pmatrix} E_{0,0} & C \\ C^T & 0 \end{pmatrix}$! By the exact same bipartite + **U2** lemma as Conjecture 17:
   - $H_{2n}^{(0)}(r_{b,c}) = (-1)^n \det(C_n)^2 \implies H_{4k}^{(0)} = b^{4k}, \quad H_{4k+2}^{(0)} = -b^{4k} c^2$.
   - $H_{2n+1}^{(0)}(r_{b,c}) = (-1)^n \bigl(b^n H_n^{(1)}(r)\bigr)^2 = (-1)^n b^{2n} \implies H_{4k+1}^{(0)} = b^{4k}, \quad H_{4k+3}^{(0)} = -b^{4k+2}$.
3. **Exact $H_m^{(1)}(r_{b,c})$:** For all $i + j + 1 \ge 2$ even, $(r_{b,c})_{i+j+1} = 0$, so even-odd conjugation splits $H_m^{(1)}(r_{b,c})$ into a **pure block-diagonal direct sum** $C_p \oplus b H_q^{(1)}(r)$ ($p = \lceil m/2 \rceil, q = \lfloor m/2 \rfloor$):
   $$H_m^{(1)}(r_{b,c}) = \det(C_p) \cdot b^q H_q^{(1)}(r).$$
4. **Paper-Folding Identity & All 4 Bullets of Conjecture 18:**
   For the paper-folding sequence $P(n) = \mathrm{A014577}(n)$ (where $2P(n)-1 = (-1)^{\lfloor (n+1)/2^{\nu_2(n+1)+1} \rfloor}$), we prove from `runsOfOnes`:
   $$H_{2n+1}^{(1)}(r) \cdot H_{2n+2}^{(1)}(r) = 2 P(n) - 1 \qquad (\forall n \ge 0).$$
   Substituting $H^{(0)}(r_{b,c})$ and $H^{(1)}(r_{b,c})$ into the Stieltjes ratios immediately proves all 4 bullets of Conjecture 18 (cleared of denominators over $\mathbb{Z}$ for ALL $b, c \in \mathbb{Z}$, and as exact ratios for $b, c \ne 0$):
   - $s(8n) = s(8n+5) = c$,
   - $s(8n+1) = s(8n+4) = -c$,
   - $s(8n+3) = -s(8n+2) = (-1)^n b / c^2$,
   - $s(8n+7) = -s(8n+6) = (2 P(n) - 1) / b$.

---

## 3. Conjecture 22 — Exact Signed Identity $h_n^2 = (-1)^{n+1}(|H_{n+1}| - |H_n|)$ & Universal Desnanot–Jacobi Proof

Let $H_n = H_{n+1}^{(0)}(1 - r)$ and $h_n = H_{n+1}^{(0)}(\Delta r)$ where $(\Delta r)_k = r_{k+1} - r_k$.

**Step 1 — Universal Exact-$\mathbb{Z}$ Desnanot–Jacobi Identity (For EVERY Sequence $a : \mathbb{N} \to \mathbb{Z}$):**
Apply the Desnanot–Jacobi (Sylvester/Dodgson) condensation identity to the symmetric $(n+3) \times (n+3)$ bordered matrix $B_{n+2} = \begin{pmatrix} 1 & \mathbf{1}^T \\ \mathbf{1} & H_{n+2}^{(0)}(a) \end{pmatrix}$ deleting rows/cols $\{0, n+2\}$:
$$\det(B_{n+2})\,\det(B_{n+2}^{(0,n+2;0,n+2)}) = \det(B_{n+2}^{(0;0)})\,\det(B_{n+2}^{(n+2;n+2)}) - \det(B_{n+2}^{(0;n+2)})^2.$$
Using $\det(B_m) = (-1)^m H_m^{(0)}(1 - a)$, $\det(B_{n+2}^{(0;0)}) = H_{n+2}^{(0)}(a)$, $\det(B_{n+2}^{(0,n+2;0,n+2)}) = H_{n+1}^{(0)}(a)$, and $\det(B_{n+2}^{(0;n+2)}) = \pm h_n(\Delta a)$ (via adjacent row differences $R_{i+1} - R_i$ eliminating column $0$), we obtain for EVERY $a : \mathbb{N} \to \mathbb{Z}$ and $n \ge 0$:
$$h_n(\Delta a)^2 = (-1)^{n+1}\Bigl(H_{n+1}(1 - a)\, H_{n+1}^{(0)}(a) + H_n(1 - a)\, H_{n+2}^{(0)}(a)\Bigr).$$

**Step 2 — Exact-$\mathbb{Z}$ Positivity Proof of $S_m \ge 1$ (No Matrix Inverses Needed!):**
Define three exact integer sequences for the Rueppel series $r$:
- $S_m = 1 - (-1)^m H_m^{(0)}(r)\, H_m^{(0)}(1 - r)$ ($m \ge 1$; note $S_{n+1} - 1 = (-1)^{\lfloor n/2 \rfloor} H_n$),
- $T_n = 1 - (-1)^n H_n^{(1)}(r)\, H_n^{(1)}(1 - r)$ ($n \ge 0$, with $T_0 = 0$),
- $u_m = H_m^{(0)}(r) \cdot \det\bigl(R_m \text{ with col } 0 \leftarrow \mathbf{1}\bigr)$ ($m \ge 1$).

By pure exact-$\mathbb{Z}$ even-odd block determinant factorization (using $r_{2k} = \delta_{k,0}$, $r_{2k+1} = r_k$, and $\det(R_m)^2 = 1$):
1. $u_{2n} = u_n$,
2. $S_{2n} = 2 S_n - u_n^2$ (hence $S_{2n} - u_{2n}^2 = 2(S_n - u_n^2)$),
3. $S_{2n+1} - u_{2n+1}^2 = 2 T_n$,
4. $T_n = S_{\lceil n/2 \rceil} + T_{\lfloor n/2 \rfloor}$.

Simultaneous strong induction immediately yields $S_m \ge 1$, $S_m - u_m^2 \ge 0$, and $T_n \ge 1$ for **ALL** $m, n \ge 1$ (with equality $S_m = 1 \iff H_{m-1} = 0 \iff m = 2^k$)!

**Step 3 — Exact Signed Resolution of Conjecture 22:**
Since $(-1)^{\lfloor n/2 \rfloor} H_n = S_{n+1} - 1 \ge 0$ for all $n \ge 0$, we have $H_n = (-1)^{\lfloor n/2 \rfloor} |H_n|$ everywhere. Substituting $H_n$ and $H_m^{(0)}(r) = (-1)^{\lfloor m/2 \rfloor}$ into Step 1 yields the **exact signed law**:
$$h_n^2 = (-1)^{n+1}\bigl(|H_{n+1}| - |H_n|\bigr) \qquad (\forall n \ge 0).$$
Consequently:
- $|h_n|^2 = \bigl||H_{n+1}| - |H_n|\bigr|$ (i.e. $|h_n| = \sqrt{\bigl||H_{n+1}| - |H_n|\bigr|}$) for **every** $n \ge 0$;
- $|H_{n+1}| - |H_n| = +h_n^2 \ge 0$ for every **odd** $n$, while $|H_{n+1}| - |H_n| = -h_n^2 \le 0$ for every **even** $n$ (clarifying the missing outer absolute value in Barry's printed equation when $n$ is even and $h_n \ne 0$, e.g. $n = 2$: $|H_3| - |H_2| = 0 - 1 = -1$). $\blacksquare$
