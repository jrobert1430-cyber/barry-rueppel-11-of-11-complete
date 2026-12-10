/-!
# Proof of Paul Barry's Conjecture 11 (`arXiv:2107.00442`)

Formalizes a complete, self-contained, elementary proof (zero Mathlib, pure Lean 4 `Init`)
of Conjecture 11 of Paul Barry, *"Conjectures and results on some generalized Rueppel sequences"*
(`arXiv:2107.00442`, corresponding to `google-deepmind/formal-conjectures` PR `#10092`):

Let $r(x^2) = \sum_{k \ge 0} x^{2(2^k - 1)} \in \mathbb{Z}\llbracket x \rrbracket$, let
$$A(x) = 1 - x + \frac{x^2}{r(x^2)} = \sum_{m \ge 0} a_m x^m \in \mathbb{Z}\llbracket x \rrbracket,$$
and let $h_n = \det\big(a_{i+j}\big)_{0 \le i,j \le n} \in \mathbb{Z}$ be the Hankel transform.
Then for every $n \in \mathbb{N}$,
$$h_n \bmod 2 = \begin{cases} 0 & \text{if } n \equiv 1 \text{ or } 6 \pmod 8, \\ 1 & \text{otherwise.} \end{cases}$$

## Proof Architecture
1. **Exact mod-2 inversion of $r(x^2)$:** Over $\mathbb{F}_2\llbracket x \rrbracket$,
   $r(x^2)(1 + x^2 r(x^2)) = r(x^2) + x^2 r(x^4) = 1$, giving
   $a_0 \equiv a_1 \equiv 1$, $a_{2m+1} \equiv 0$ ($m \ge 1$), $a_{2m} \equiv b_m$ where
   $b_0 = b_1 = 1$ and $b_{m+2} = \mathbf{1}_{m = 2^k - 1}$.
2. **Reflected-Pascal triangles $L_0, L_1$ over $\mathbb{F}_2$:** Unit lower-triangular arrays
   satisfying the doubling laws $L_0(m,0) = R(m)$, $L_1(m,0) = R(m+1)$, the Hankel Gram
   identities $\bigoplus_k L_0(i,k) L_0(j,k) = R(i+j)$ and $\bigoplus_k L_1(i,k) L_1(j,k) = R(i+j+1)$,
   and telescoping inner products with $w(k) = \mathbf{1}_{2 \mid k}$ and $v(k) = 1$.
3. **Exact $\mathbb{F}_2$ congruence factorization:** Permuting even indices before odd indices
   gives $P H_n P^T = \mathcal{L} C_{p,q} \mathcal{L}^T$ and $\mathcal{U} C_{p,q} \mathcal{U}^T = D_{p,q}$,
   where $\mathcal{L}$ is unit lower-triangular, $\mathcal{U}$ is unit upper-triangular, and
   $D_{p,q}$ is the identity except on $\{0, p\}$ where its $2\times 2$ block is
   $\begin{pmatrix}\alpha_p & 1 \\ 1 & \beta_q\end{pmatrix}$.
4. **Leibniz determinant over $\mathbb{Z}$ and $\mathbb{F}_2$:** Elementary row/column operations
   and transpose/conjugation invariance reduce $\det_{\mathbb{Z}}(H_n) \bmod 2 = \det_{\mathbb{F}_2}(D_{p,q})
   = (\alpha_p \land \beta_q) \oplus 1 = \mathbf{1}_{n \bmod 8 \notin \{1, 6\}}$.
-/

namespace BarryRueppelHankel

-- ============================================================================
-- Section 1: Generic Finite Sums, Products, and Xor Sums
-- ============================================================================

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

def xorNat : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorNat n f) (f n)

def andNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => andNat n f && f n

def prodInt : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodInt n f * f n

def oddInt (x : Int) : Bool := decide (x % 2 ≠ 0)

theorem oddInt_zero : oddInt 0 = false := rfl
theorem oddInt_one : oddInt 1 = true := rfl
theorem oddInt_neg_one : oddInt (-1) = true := rfl

theorem oddInt_add (a b : Int) : oddInt (a + b) = xor (oddInt a) (oddInt b) := by
  unfold oddInt
  have h : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [h, ha, hb]

theorem oddInt_neg (a : Int) : oddInt (-a) = oddInt a := by
  unfold oddInt
  have : (-a) % 2 = 0 ↔ a % 2 = 0 := by omega
  by_cases h : a % 2 = 0 <;> simp_all

theorem oddInt_mul (a b : Int) : oddInt (a * b) = (oddInt a && oddInt b) := by
  unfold oddInt
  have h : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Int.mul_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [h, ha, hb]

theorem oddInt_iff_emod (x : Int) : x % 2 = if oddInt x then 1 else 0 := by
  unfold oddInt
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with hx | hx <;> simp [hx]

theorem oddInt_sumInt (n : Nat) (f : Nat → Int) :
    oddInt (sumInt n f) = xorNat n (fun i => oddInt (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, xorNat, oddInt_add, ih]

theorem oddInt_prodInt (n : Nat) (f : Nat → Int) :
    oddInt (prodInt n f) = andNat n (fun i => oddInt (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodInt, andNat, oddInt_mul, ih]

theorem xor_comm_b (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
theorem xor_assoc_b (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem xor_self_b (a : Bool) : xor a a = false := by cases a <;> rfl
theorem xor_false_l (a : Bool) : xor false a = a := by cases a <;> rfl
theorem xor_false_r (a : Bool) : xor a false = a := by cases a <;> rfl
theorem and_xor_l (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem and_xor_r (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xorNat_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i < n, f i = g i) :
    xorNat n f = xorNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem xorNat_false (n : Nat) (f : Nat → Bool) (h : ∀ i < n, f i = false) :
    xorNat n f = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorNat, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    rfl

theorem xorNat_xor (n : Nat) (f g : Nat → Bool) :
    xorNat n (fun i => xor (f i) (g i)) = xor (xorNat n f) (xorNat n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorNat, ih]
    cases xorNat n f <;> cases xorNat n g <;> cases f n <;> cases g n <;> rfl

theorem xorNat_and_const_r (n : Nat) (f : Nat → Bool) (c : Bool) :
    xorNat n (fun i => f i && c) = (xorNat n f && c) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
    simp only [xorNat, ih, and_xor_l]

theorem xorNat_and_const_l (n : Nat) (c : Bool) (f : Nat → Bool) :
    xorNat n (fun i => c && f i) = (c && xorNat n f) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
    simp only [xorNat, ih, and_xor_r]

theorem xorNat_swap (m n : Nat) (f : Nat → Nat → Bool) :
    xorNat m (fun i => xorNat n (fun j => f i j)) =
    xorNat n (fun j => xorNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [xorNat]
    symm
    exact xorNat_false n _ (fun _ _ => rfl)
  | succ m ih =>
    simp only [xorNat, ih, xorNat_xor]

theorem xorNat_succ_shift (n : Nat) (f : Nat → Bool) :
    xorNat (n + 1) f = xor (f 0) (xorNat n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp [xorNat]
  | succ n ih =>
    simp only [xorNat] at ih ⊢
    rw [ih, xor_assoc_b]

theorem xorNat_add (a b : Nat) (f : Nat → Bool) :
    xorNat (a + b) f = xor (xorNat a f) (xorNat b (fun i => f (a + i))) := by
  induction b with
  | zero => simp [xorNat]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := Nat.add_assoc a b 1
    rw [h1]
    simp only [xorNat, ih, xor_assoc_b]

theorem xorNat_split {N a b : Nat} (h : N = a + b) (f : Nat → Bool) :
    xorNat N f = xor (xorNat a f) (xorNat b (fun i => f (a + i))) := by
  subst h; exact xorNat_add a b f

theorem xorNat_single {n k : Nat} (hk : k < n) (f : Nat → Bool)
    (hz : ∀ i < n, i ≠ k → f i = false) :
    xorNat n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [xorNat]
    by_cases hkn : k = n
    · subst hkn
      have hprev : xorNat k f = false :=
        xorNat_false k f (fun i hi => hz i (Nat.lt_succ_of_lt hi) (by omega))
      rw [hprev, xor_false_l]
    · have hlt : k < n := by omega
      have hfn : f n = false := hz n (Nat.lt_succ_self n) (by omega)
      rw [ih hlt (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne), hfn, xor_false_r]

theorem xorNat_extend {m n : Nat} (hmn : m ≤ n) (f : Nat → Bool)
    (hz : ∀ i, m ≤ i → i < n → f i = false) :
    xorNat n f = xorNat m f := by
  have hk : n = m + (n - m) := by omega
  rw [hk, xorNat_add]
  have hz2 : xorNat (n - m) (fun i => f (m + i)) = false :=
    xorNat_false (n - m) _ (fun i hi => hz (m + i) (by omega) (by omega))
  rw [hz2, xor_false_r]

theorem xorNat_rev (n : Nat) (f : Nat → Bool) :
    xorNat n (fun i => f (n - 1 - i)) = xorNat n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xorNat_succ_shift]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have h1 : xorNat n (fun i => f (n + 1 - 1 - (i + 1))) = xorNat n (fun i => f (n - 1 - i)) :=
      xorNat_congr (fun i _ => by congr 1; omega)
    rw [h1, ih, xorNat, xor_comm_b]

theorem xorNat_two_pairs (n : Nat) (f : Nat → Bool) :
    xorNat (2 * n) f = xor (xorNat n (fun i => f (2 * i))) (xorNat n (fun i => f (2 * i + 1))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h]
    simp only [xorNat, ih]
    cases xorNat n (fun i => f (2 * i)) <;>
    cases xorNat n (fun i => f (2 * i + 1)) <;>
    cases f (2 * n) <;> cases f (2 * n + 1) <;> rfl

-- ============================================================================
-- Section 2: Rueppel Sequence, Exact Integer Inverse, and Barry Series
-- ============================================================================

/-- `R m = true` iff `m = 2^k - 1` for some `k : Nat`. -/
def R : Nat → Bool
  | 0 => true
  | n + 1 => if n % 2 == 0 then R (n / 2) else false

theorem R_zero : R 0 = true := by unfold R; rfl
theorem R_two_mul_add_one (m : Nat) : R (2 * m + 1) = R m := by
  rw [R]
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  simp [h1, h2]

theorem R_two_mul_add_two (m : Nat) : R (2 * m + 2) = false := by
  have h : 2 * m + 2 = (2 * m + 1) + 1 := by omega
  rw [h, R]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  simp [h1]

theorem R_eq_true_iff (m : Nat) : R m = true ↔ ∃ k : Nat, m = 2 ^ k - 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      constructor
      · intro _; exact ⟨0, rfl⟩
      · intro _; exact R_zero
    | succ n =>
      by_cases he : n % 2 = 0
      · have hEq : n + 1 = 2 * (n / 2) + 1 := by omega
        rw [hEq, R_two_mul_add_one, ih (n / 2) (by omega)]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [Nat.pow_succ]; omega
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k' =>
            refine ⟨k', ?_⟩
            have hpow : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
            rw [Nat.pow_succ] at hk; omega
      · have hEq : n + 1 = 2 * (n / 2) + 2 := by omega
        rw [hEq, R_two_mul_add_two]
        constructor
        · intro h; cases h
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k' =>
            have hpow : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
            rw [Nat.pow_succ] at hk
            omega

/-- Exact integer generating function coefficients of `r(x^2) = ∑_{k ≥ 0} x^{2(2^k - 1)}`. -/
def rueppelSq (n : Nat) : Int :=
  if n % 2 = 0 ∧ R (n / 2) = true then 1 else 0

theorem rueppelSq_zero : rueppelSq 0 = 1 := by simp [rueppelSq, R_zero]

theorem rueppelSq_eq_one_iff (n : Nat) :
    rueppelSq n = 1 ↔ ∃ k : Nat, n = 2 * (2 ^ k - 1) := by
  unfold rueppelSq
  constructor
  · intro h
    by_cases hc : n % 2 = 0 ∧ R (n / 2) = true
    · rcases (R_eq_true_iff (n / 2)).mp hc.2 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    · simp [hc] at h
  · rintro ⟨k, rfl⟩
    have h1 : (2 * (2 ^ k - 1)) % 2 = 0 := by omega
    have h2 : (2 * (2 ^ k - 1)) / 2 = 2 ^ k - 1 := by omega
    have h3 : R (2 ^ k - 1) = true := (R_eq_true_iff _).mpr ⟨k, rfl⟩
    simp [h1, h2, h3]

theorem rueppelSq_eq_zero_iff (n : Nat) :
    rueppelSq n = 0 ↔ ¬ ∃ k : Nat, n = 2 * (2 ^ k - 1) := by
  have h01 : rueppelSq n = 1 ∨ rueppelSq n = 0 := by
    unfold rueppelSq; split <;> simp
  constructor
  · intro h0 hex
    have h1 := (rueppelSq_eq_one_iff n).mpr hex
    omega
  · intro hne
    rcases h01 with h1 | h0
    · exact False.elim (hne ((rueppelSq_eq_one_iff n).mp h1))
    · exact h0

theorem oddInt_rueppelSq (n : Nat) :
    oddInt (rueppelSq n) = (decide (n % 2 = 0) && R (n / 2)) := by
  unfold rueppelSq
  by_cases h1 : n % 2 = 0
  · cases h2 : R (n / 2) <;> simp [h1, oddInt]
  · simp [h1, oddInt]

/-- Cauchy product of formal power series over `ℤ`. -/
def cauchyProd (f g : Nat → Int) (n : Nat) : Int :=
  sumInt (n + 1) (fun i => f i * g (n - i))

/-- Exact integer reciprocal `1 / r(x^2)` in `ℤ⟦x⟧`. -/
def rueppelSqInv : Nat → Int
  | 0 => 1
  | n + 1 => - sumInt (n + 1) (fun i => rueppelSq (i + 1) * rueppelSqInv (n - i))

theorem rueppelSqInv_zero : rueppelSqInv 0 = 1 := by unfold rueppelSqInv; rfl

theorem cauchyProd_rueppelSq_inv (n : Nat) :
    cauchyProd rueppelSq rueppelSqInv n = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    simp [cauchyProd, sumInt, rueppelSq_zero, rueppelSqInv_zero]
  | succ n =>
    unfold cauchyProd
    have hsplit : ∀ k (f : Nat → Int),
        sumInt (k + 1) f = f 0 + sumInt k (fun i => f (i + 1)) := by
      intro k f
      induction k with
      | zero => simp [sumInt]
      | succ k ih =>
        simp only [sumInt] at ih ⊢
        omega
    rw [hsplit (n + 1)]
    simp only [Nat.sub_zero, rueppelSq_zero, Int.one_mul]
    have hsub : sumInt (n + 1) (fun i => rueppelSq (i + 1) * rueppelSqInv (n + 1 - (i + 1))) =
        sumInt (n + 1) (fun i => rueppelSq (i + 1) * rueppelSqInv (n - i)) :=
      sumInt_congr (fun i _ => by rw [Nat.add_sub_add_right])
    rw [hsub, rueppelSqInv]
    omega

theorem rueppelSqInv_unique (c : Nat → Int)
    (hc : ∀ n, cauchyProd rueppelSq c n = if n = 0 then 1 else 0) :
    ∀ n, c n = rueppelSqInv n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      have h0 := hc 0
      simp [cauchyProd, sumInt, rueppelSq_zero] at h0
      rw [h0, rueppelSqInv_zero]
    | succ n =>
      have hn := hc (n + 1)
      have hsplit : ∀ k (f : Nat → Int),
          sumInt (k + 1) f = f 0 + sumInt k (fun i => f (i + 1)) := by
        intro k f
        induction k with
        | zero => simp [sumInt]
        | succ k ih' => simp only [sumInt] at ih' ⊢; omega
      unfold cauchyProd at hn
      rw [hsplit (n + 1)] at hn
      simp only [Nat.sub_zero, rueppelSq_zero, Int.one_mul, Nat.succ_ne_zero, ↓reduceIte] at hn
      have hcongr : sumInt (n + 1) (fun i => rueppelSq (i + 1) * c (n + 1 - (i + 1))) =
          sumInt (n + 1) (fun i => rueppelSq (i + 1) * rueppelSqInv (n - i)) :=
        sumInt_congr (fun i hi => by
          have hlt : n - i < n + 1 := by omega
          have heq : n + 1 - (i + 1) = n - i := by omega
          rw [heq, ih (n - i) hlt])
      rw [hcongr] at hn
      rw [rueppelSqInv]
      omega

/-- The exact integer Barry sequence `A(x) = 1 - x + x^2 / r(x^2)`. -/
def barrySeq : Nat → Int
  | 0 => 1
  | 1 => -1
  | n + 2 => rueppelSqInv n

/-- Mod-2 candidate inverse `g(x) = 1 + x^2 r(x^2)` over `Bool`. -/
def gMod2 : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => oddInt (rueppelSq n)

/-- Key F₂ squaring identity: `∑_{i=0}^{2m} f(i) f(2m - i) = f(m)` in `Bool`. -/
theorem xorNat_self_conv_even (f : Nat → Bool) (m : Nat) :
    xorNat (2 * m + 1) (fun i => f i && f (2 * m - i)) = f m := by
  have h1 : 2 * m + 1 = m + (m + 1) := by omega
  rw [xorNat_split h1, xorNat_succ_shift]
  have hmid : (f (m + 0) && f (2 * m - (m + 0))) = f m := by
    have hsub : 2 * m - (m + 0) = m := by omega
    rw [hsub, Nat.add_zero]
    cases f m <;> rfl
  rw [hmid]
  have htail : xorNat m (fun i => f (m + (i + 1)) && f (2 * m - (m + (i + 1)))) =
      xorNat m (fun i => f i && f (2 * m - i)) := by
    rw [← xorNat_rev m (fun i => f i && f (2 * m - i))]
    apply xorNat_congr
    intro i hi
    have e2 : 2 * m - (m + (i + 1)) = m - 1 - i := by omega
    have e1 : m + (i + 1) = 2 * m - (m - 1 - i) := by omega
    rw [e2, e1, Bool.and_comm]
  rw [htail]
  cases xorNat m (fun i => f i && f (2 * m - i)) <;> cases f m <;> rfl

/-- Key F₂ squaring identity: `∑_{i=0}^{2m+1} f(i) f(2m+1 - i) = 0` in `Bool`. -/
theorem xorNat_self_conv_odd (f : Nat → Bool) (m : Nat) :
    xorNat (2 * m + 2) (fun i => f i && f (2 * m + 1 - i)) = false := by
  have h1 : 2 * m + 2 = (m + 1) + (m + 1) := by omega
  rw [xorNat_split h1]
  have htail : xorNat (m + 1) (fun i => f ((m + 1) + i) && f (2 * m + 1 - ((m + 1) + i))) =
      xorNat (m + 1) (fun i => f i && f (2 * m + 1 - i)) := by
    rw [← xorNat_rev (m + 1) (fun i => f i && f (2 * m + 1 - i))]
    apply xorNat_congr
    intro i hi
    have e2 : 2 * m + 1 - ((m + 1) + i) = m + 1 - 1 - i := by omega
    have e1 : (m + 1) + i = 2 * m + 1 - (m + 1 - 1 - i) := by omega
    rw [e2, e1, Bool.and_comm]
  rw [htail, xor_self_b]

/-- Step 1: `r(x^2) * g(x) = 1 (mod 2)` in `F₂⟦x⟧`. -/
theorem rueppelSq_mul_gMod2 (n : Nat) :
    xorNat (n + 1) (fun i => oddInt (rueppelSq i) && gMod2 (n - i)) = decide (n = 0) := by
  cases n with
  | zero => simp [xorNat, rueppelSq_zero, oddInt_one, gMod2]
  | succ n =>
    cases n with
    | zero =>
      simp only [xorNat, Nat.sub_zero, Nat.sub_self, gMod2, rueppelSq_zero, oddInt_one,
        Bool.and_false, xor_false_l]
      rw [oddInt_rueppelSq]
      simp
    | succ n =>
      -- n + 2 ≥ 2: split off i = n + 2 (giving gMod2 0 = true) and i = n + 1 (giving gMod2 1 = false)
      change xor (xor (xorNat (n + 1) (fun i => oddInt (rueppelSq i) && gMod2 (n + 2 - i)))
                      (oddInt (rueppelSq (n + 1)) && gMod2 (n + 2 - (n + 1))))
                 (oddInt (rueppelSq (n + 2)) && gMod2 (n + 2 - (n + 2))) = decide (n + 2 = 0)
      have hsub1 : n + 2 - (n + 1) = 1 := by omega
      have hsub2 : n + 2 - (n + 2) = 0 := by omega
      rw [hsub1, hsub2]
      have hg1 : gMod2 1 = false := rfl
      have hg0 : gMod2 0 = true := rfl
      rw [hg1, hg0]
      simp only [Bool.and_false, Bool.and_true, xor_false_r]
      have hconv : xorNat (n + 1) (fun i => oddInt (rueppelSq i) && gMod2 (n + 2 - i)) =
          xorNat (n + 1) (fun i => oddInt (rueppelSq i) && oddInt (rueppelSq (n - i))) := by
        apply xorNat_congr
        intro i hi
        have heq : n + 2 - i = (n - i) + 2 := by omega
        rw [heq, gMod2]
      rw [hconv]
      by_cases he : n % 2 = 0
      · have hn : n = 2 * (n / 2) := by omega
        have hlen : n + 1 = 2 * (n / 2) + 1 := by omega
        have hsub : xorNat (n + 1) (fun i => oddInt (rueppelSq i) && oddInt (rueppelSq (n - i))) =
            xorNat (2 * (n / 2) + 1) (fun i => oddInt (rueppelSq i) && oddInt (rueppelSq (2 * (n / 2) - i))) := by
          rw [hlen]; exact xorNat_congr (fun i _ => by rw [← hn])
        rw [hsub, xorNat_self_conv_even]
        have hlhs : oddInt (rueppelSq (n + 2)) = R (n / 2 + 1) := by
          rw [oddInt_rueppelSq]
          have h1 : (n + 2) % 2 = 0 := by omega
          have h2 : (n + 2) / 2 = n / 2 + 1 := by omega
          simp [h1, h2]
        rw [hlhs, oddInt_rueppelSq]
        by_cases h2 : (n / 2) % 2 = 0
        · have h3 : n / 2 + 1 = 2 * (n / 4) + 1 := by omega
          have h4 : (n / 2) / 2 = n / 4 := by omega
          rw [h3, R_two_mul_add_one, h4]
          simp [h2]
        · have hk : n / 2 + 1 = 2 * ((n / 2) / 2) + 2 := by omega
          rw [hk, R_two_mul_add_two]
          simp [h2]
      · have hn : n = 2 * (n / 2) + 1 := by omega
        have hlen : n + 1 = 2 * (n / 2) + 2 := by omega
        have hsub : xorNat (n + 1) (fun i => oddInt (rueppelSq i) && oddInt (rueppelSq (n - i))) =
            xorNat (2 * (n / 2) + 2) (fun i => oddInt (rueppelSq i) && oddInt (rueppelSq (2 * (n / 2) + 1 - i))) := by
          rw [hlen]; exact xorNat_congr (fun i _ => by rw [← hn])
        rw [hsub, xorNat_self_conv_odd, xor_false_l, oddInt_rueppelSq]
        have hodd : (n + 2) % 2 ≠ 0 := by omega
        simp only [hodd, decide_false, Bool.false_and]
        rfl

/-- Exact mod-2 characterization of `rueppelSqInv`. -/
theorem oddInt_rueppelSqInv (n : Nat) : oddInt (rueppelSqInv n) = gMod2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h1 : oddInt (cauchyProd rueppelSq rueppelSqInv n) = decide (n = 0) := by
      rw [cauchyProd_rueppelSq_inv]
      by_cases h0 : n = 0 <;> simp [h0, oddInt]
    unfold cauchyProd at h1
    rw [oddInt_sumInt] at h1
    have h2 := rueppelSq_mul_gMod2 n
    have h3 : xorNat (n + 1) (fun i => oddInt (rueppelSq i * rueppelSqInv (n - i))) =
        xorNat (n + 1) (fun i => oddInt (rueppelSq i) && oddInt (rueppelSqInv (n - i))) :=
      xorNat_congr (fun i _ => oddInt_mul _ _)
    rw [h3] at h1
    rw [xorNat_succ_shift] at h1 h2
    simp only [Nat.sub_zero, rueppelSq_zero, oddInt_one, Bool.true_and] at h1 h2
    have htail : xorNat n (fun i => oddInt (rueppelSq (i + 1)) && oddInt (rueppelSqInv (n - (i + 1)))) =
        xorNat n (fun i => oddInt (rueppelSq (i + 1)) && gMod2 (n - (i + 1))) :=
      xorNat_congr (fun i hi => by rw [ih (n - (i + 1)) (by omega)])
    rw [htail] at h1
    have heq : xor (oddInt (rueppelSqInv n)) (xorNat n (fun i => oddInt (rueppelSq (i + 1)) && gMod2 (n - (i + 1)))) =
        xor (gMod2 n) (xorNat n (fun i => oddInt (rueppelSq (i + 1)) && gMod2 (n - (i + 1)))) := by
      rw [h1, h2]
    revert heq
    cases oddInt (rueppelSqInv n) <;> cases gMod2 n <;>
    cases xorNat n (fun i => oddInt (rueppelSq (i + 1)) && gMod2 (n - (i + 1))) <;>
    simp

/-- Mod-2 even-index subsequence `b_0 = 1, b_1 = 1, b_{m+2} = R m`. -/
def bSeq : Nat → Bool
  | 0 => true
  | 1 => true
  | m + 2 => R m

/-- Exact mod-2 formula for `barrySeq`. -/
theorem oddInt_barrySeq (m : Nat) :
    oddInt (barrySeq m) =
      if m = 1 then true
      else if m % 2 = 0 then bSeq (m / 2)
      else false := by
  cases m with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ m =>
      simp only [barrySeq, oddInt_rueppelSqInv, gMod2]
      cases m with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ m =>
          simp only [oddInt_rueppelSq]
          have hne : m + 4 ≠ 1 := by omega
          simp only [hne, ↓reduceIte]
          by_cases he : m % 2 = 0
          · have h1 : (m + 4) % 2 = 0 := by omega
            have h2 : (m + 4) / 2 = m / 2 + 2 := by omega
            simp [he, h1, h2, bSeq]
          · have h1 : (m + 4) % 2 ≠ 0 := by omega
            simp [he, h1]

theorem oddInt_barrySeq_even (k : Nat) : oddInt (barrySeq (2 * k)) = bSeq k := by
  rw [oddInt_barrySeq]
  have h1 : 2 * k ≠ 1 := by omega
  have h2 : (2 * k) % 2 = 0 := by omega
  have h3 : (2 * k) / 2 = k := by omega
  simp [h1, h2, h3]

theorem oddInt_barrySeq_odd (k : Nat) : oddInt (barrySeq (2 * k + 1)) = decide (k = 0) := by
  rw [oddInt_barrySeq]
  cases k with
  | zero => rfl
  | succ k =>
    have h1 : 2 * (k + 1) + 1 ≠ 1 := by omega
    have h2 : (2 * (k + 1) + 1) % 2 ≠ 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    rfl

-- ============================================================================
-- Section 3: Reflected-Pascal Triangles L₀ and L₁ over F₂
-- ============================================================================

def L0 : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | i + 1, 0 => xor (L0 i 0) (L0 i 1)
  | i + 1, j + 1 => xor (L0 i j) (L0 i (j + 2))

def L1 : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | i + 1, 0 => L1 i 1
  | i + 1, j + 1 => xor (L1 i j) (L1 i (j + 2))

theorem L0_gt_zero : ∀ i j, i < j → L0 i j = false := by
  intro i
  induction i with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ _ => rfl
  | succ i ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      simp only [L0, ih j (by omega), ih (j + 2) (by omega), xor_false_l]

theorem L0_diag (i : Nat) : L0 i i = true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [L0, ih, L0_gt_zero i (i + 2) (by omega), xor_false_r]

theorem L1_gt_zero : ∀ i j, i < j → L1 i j = false := by
  intro i
  induction i with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ _ => rfl
  | succ i ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      simp only [L1, ih j (by omega), ih (j + 2) (by omega), xor_false_l]

theorem L1_diag (i : Nat) : L1 i i = true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [L1, ih, L1_gt_zero i (i + 2) (by omega), xor_false_r]

/-- Doubling identities for `L0` (proved simultaneously by induction on `n`). -/
theorem L0_double (n : Nat) :
    (∀ k, L0 (2 * n) (2 * k) = if n = 0 then decide (k = 0)
          else if k = 0 then false else xor (L0 (n - 1) (k - 1)) (L0 (n - 1) k)) ∧
    (∀ k, L0 (2 * n) (2 * k + 1) = if n = 0 then false
          else xor (L0 (n - 1) k) (L0 (n - 1) (k + 1))) ∧
    (∀ k, L0 (2 * n + 1) (2 * k) = L0 n k) ∧
    (∀ k, L0 (2 * n + 1) (2 * k + 1) = L0 n k) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; cases k <;> rfl
    · intro k; rfl
    · intro k; cases k <;> rfl
    · intro k; cases k <;> rfl
  | succ n ih =>
    rcases ih with ⟨_, _, h2n1e, h2n1o⟩
    have hEven : ∀ k, L0 (2 * (n + 1)) (2 * k) =
        if k = 0 then false else xor (L0 n (k - 1)) (L0 n k) := by
      intro k
      have hidx : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [hidx]
      cases k with
      | zero =>
        have e0 := h2n1e 0
        have o0 := h2n1o 0
        simp only [Nat.mul_zero, Nat.zero_add] at e0 o0
        rw [Nat.mul_zero, L0, e0, o0, xor_self_b]; rfl
      | succ k =>
        have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hk, L0]
        have h3 : (2 * k + 1) + 2 = 2 * (k + 1) + 1 := by omega
        rw [h3, h2n1o k, h2n1o (k + 1)]
        simp
    have hOdd : ∀ k, L0 (2 * (n + 1)) (2 * k + 1) = xor (L0 n k) (L0 n (k + 1)) := by
      intro k
      have hidx : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [hidx, L0]
      have h3 : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [h3, h2n1e k, h2n1e (k + 1)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; simpa using hEven k
    · intro k; simpa using hOdd k
    · intro k
      cases k with
      | zero =>
        rw [Nat.mul_zero, L0]
        have he0 := hEven 0
        have ho0 := hOdd 0
        simp only [Nat.mul_zero, ↓reduceIte, Nat.zero_add] at he0 ho0
        rw [he0, ho0, xor_false_l]; rfl
      | succ k =>
        have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hk, L0]
        have h3 : (2 * k + 1) + 2 = 2 * (k + 1) + 1 := by omega
        rw [h3, hOdd k, hOdd (k + 1)]
        simp only [L0]
        cases L0 n k <;> cases L0 n (k + 1) <;> cases L0 n (k + 2) <;> rfl
    · intro k
      rw [L0]
      have h3 : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [h3, hEven k, hEven (k + 1)]
      cases k with
      | zero =>
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, L0, xor_false_l]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, L0]
        cases L0 n k <;> cases L0 n (k + 1) <;> cases L0 n (k + 2) <;> rfl

theorem L0_col0 (m : Nat) : L0 m 0 = R m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => rw [R_zero]; rfl
    | succ m =>
      by_cases he : m % 2 = 0
      · have hEq : m + 1 = 2 * (m / 2) + 1 := by omega
        rw [hEq, R_two_mul_add_one]
        have hD := (L0_double (m / 2)).2.2.1 0
        simp only [Nat.mul_zero] at hD
        rw [hD, ih (m / 2) (by omega)]
      · have hEq2 : m + 1 = 2 * (m / 2) + 2 := by omega
        rw [hEq2, R_two_mul_add_two]
        have hD := (L0_double (m / 2 + 1)).1 0
        simp only [Nat.mul_zero, Nat.succ_ne_zero, ↓reduceIte] at hD
        have hsame : 2 * (m / 2) + 2 = 2 * (m / 2 + 1) := by omega
        rw [hsame, hD]

/-- Doubling identities for `L1` (proved simultaneously by induction on `n`). -/
theorem L1_double (n : Nat) :
    (∀ k, L1 (2 * n) (2 * k) = if n = 0 then decide (k = 0)
          else if k = 0 then L1 (n - 1) 0 else xor (L1 (n - 1) (k - 1)) (L1 (n - 1) k)) ∧
    (∀ k, L1 (2 * n) (2 * k + 1) = false) ∧
    (∀ k, L1 (2 * n + 1) (2 * k) = false) ∧
    (∀ k, L1 (2 * n + 1) (2 * k + 1) = L1 n k) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; cases k <;> rfl
    · intro k; rfl
    · intro k; cases k <;> rfl
    · intro k; cases k <;> rfl
  | succ n ih =>
    rcases ih with ⟨_, _, h2n1e, h2n1o⟩
    have hEven : ∀ k, L1 (2 * (n + 1)) (2 * k) =
        if k = 0 then L1 n 0 else xor (L1 n (k - 1)) (L1 n k) := by
      intro k
      have hidx : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [hidx]
      cases k with
      | zero =>
        have o0 := h2n1o 0
        simp only [Nat.mul_zero, Nat.zero_add] at o0
        rw [Nat.mul_zero, L1, o0]; rfl
      | succ k =>
        have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hk, L1]
        have h3 : (2 * k + 1) + 2 = 2 * (k + 1) + 1 := by omega
        rw [h3, h2n1o k, h2n1o (k + 1)]
        simp
    have hOdd : ∀ k, L1 (2 * (n + 1)) (2 * k + 1) = false := by
      intro k
      have hidx : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [hidx, L1]
      have h3 : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [h3, h2n1e k, h2n1e (k + 1)]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; simpa using hEven k
    · intro k; exact hOdd k
    · intro k
      cases k with
      | zero =>
        rw [Nat.mul_zero, L1]
        simpa using hOdd 0
      | succ k =>
        have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hk, L1]
        have h3 : (2 * k + 1) + 2 = 2 * (k + 1) + 1 := by omega
        rw [h3, hOdd k, hOdd (k + 1)]
        rfl
    · intro k
      rw [L1]
      have h3 : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [h3, hEven k, hEven (k + 1)]
      cases k with
      | zero =>
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, L1]
        cases L1 n 0 <;> cases L1 n 1 <;> rfl
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, L1]
        cases L1 n k <;> cases L1 n (k + 1) <;> cases L1 n (k + 2) <;> rfl

theorem L1_col0 (m : Nat) : L1 m 0 = R (m + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      have h1 : R 1 = true := by
        rw [show (1 : Nat) = 2 * 0 + 1 from rfl, R_two_mul_add_one, R_zero]
      rw [Nat.zero_add, h1]; rfl
    | succ m =>
      by_cases he : m % 2 = 0
      · have hEq : m + 1 = 2 * (m / 2) + 1 := by omega
        have hEq2 : m + 2 = 2 * (m / 2) + 2 := by omega
        rw [hEq2, R_two_mul_add_two]
        have hD := (L1_double (m / 2)).2.2.1 0
        simp only [Nat.mul_zero] at hD
        rw [hEq, hD]
      · have hEq : m + 1 = 2 * (m / 2 + 1) := by omega
        have hEq2 : m + 2 = 2 * (m / 2 + 1) + 1 := by omega
        rw [hEq2, R_two_mul_add_one]
        have hD := (L1_double (m / 2 + 1)).1 0
        simp only [Nat.mul_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hD
        rw [hEq, hD, ih (m / 2) (by omega)]

/-- Helper: reindexing `∑_{k=0}^{N} (f k ⊕ f (k+2)) * g (k+1)` when `f` vanishes past `N`. -/
theorem reindex_band (N : Nat) (f g : Nat → Bool)
    (hfN : f N = false) (hfN1 : f (N + 1) = false) :
    xorNat N (fun k => xor (f k) (f (k + 2)) && g (k + 1)) =
    xor (f 0 && g 1)
      (xor (f 1 && g 2)
        (xorNat N (fun m => if m < 2 then false else f m && xor (g (m - 1)) (g (m + 1))))) := by
  induction N with
  | zero =>
    simp only [xorNat, hfN, hfN1, Bool.false_and, xor_false_l]
  | succ N ih =>
    -- Direct proof by splitting `xorNat N (f k && g (k+1))` and `xorNat N (f (k+2) && g (k+1))`!
    clear ih
    have hsplit : xorNat (N + 1) (fun k => xor (f k) (f (k + 2)) && g (k + 1)) =
        xor (xorNat (N + 1) (fun k => f k && g (k + 1)))
            (xorNat (N + 1) (fun k => f (k + 2) && g (k + 1))) := by
      rw [← xorNat_xor]
      exact xorNat_congr (fun k _ => and_xor_l _ _ _)
    rw [hsplit]
    -- First sum: split off k=0 and k=1
    cases N with
    | zero =>
      simp only [xorNat, xor_false_l]
      have h0 : f 1 = false := hfN
      have h1 : f 2 = false := hfN1
      simp [h0, h1]
    | succ N =>
      have hA : xorNat (N + 2) (fun k => f k && g (k + 1)) =
          xor (f 0 && g 1) (xor (f 1 && g 2) (xorNat N (fun m => f (m + 2) && g (m + 3)))) := by
        rw [xorNat_succ_shift, xorNat_succ_shift]
      have hB : xorNat (N + 2) (fun k => f (k + 2) && g (k + 1)) =
          xorNat N (fun m => f (m + 2) && g (m + 1)) := by
        have hstep : xorNat (N + 2) (fun k => f (k + 2) && g (k + 1)) =
            xor (xor (xorNat N (fun k => f (k + 2) && g (k + 1)))
                     (f (N + 2) && g (N + 1)))
                (f (N + 3) && g (N + 2)) := rfl
        rw [hstep, hfN, hfN1]
        simp only [Bool.false_and, xor_false_r]
      have hC : xorNat (N + 2) (fun m => if m < 2 then false else f m && xor (g (m - 1)) (g (m + 1))) =
          xorNat N (fun m => f (m + 2) && xor (g (m + 1)) (g (m + 3))) := by
        rw [xorNat_succ_shift, xorNat_succ_shift]
        simp only [show (0 : Nat) < 2 from by omega, show (1 : Nat) < 2 from by omega,
          ↓reduceIte, xor_false_l]
        apply xorNat_congr
        intro m _
        have hne : ¬ (m + 2 < 2) := by omega
        simp [hne]
      rw [hA, hB, hC]
      have hD : xorNat N (fun m => f (m + 2) && xor (g (m + 1)) (g (m + 3))) =
          xor (xorNat N (fun m => f (m + 2) && g (m + 1)))
              (xorNat N (fun m => f (m + 2) && g (m + 3))) := by
        rw [← xorNat_xor]
        exact xorNat_congr (fun m _ => and_xor_r _ _ _)
      rw [hD]
      cases (f 0 && g 1) <;> cases (f 1 && g 2) <;>
      cases xorNat N (fun m => f (m + 2) && g (m + 1)) <;>
      cases xorNat N (fun m => f (m + 2) && g (m + 3)) <;> rfl

/-- Hankel Gram identity for `L0`: `∑_k L0 i k * L0 j k = L0 (i + j) 0 = R (i + j)`. -/
theorem L0_gram_step (i j N : Nat) (hN : i + 2 ≤ N) :
    xorNat (N + 1) (fun k => L0 (i + 1) k && L0 j k) =
    xorNat (N + 1) (fun k => L0 i k && L0 (j + 1) k) := by
  rw [xorNat_succ_shift, xorNat_succ_shift]
  have hrb := reindex_band N (L0 i) (L0 j)
    (L0_gt_zero i N (by omega)) (L0_gt_zero i (N + 1) (by omega))
  simp only [L0]
  rw [hrb]
  -- Split RHS past m = 1
  have hNge2 : 2 ≤ N + 1 := by omega
  have hRHS : xorNat N (fun k => L0 i (k + 1) && xor (L0 j k) (L0 j (k + 2))) =
      xor (L0 i 1 && xor (L0 j 0) (L0 j 2))
          (xorNat N (fun m => if m < 2 then false else L0 i m && xor (L0 j (m - 1)) (L0 j (m + 1)))) := by
    cases N with
    | zero => omega
    | succ N =>
      cases N with
      | zero => omega
      | succ N =>
        rw [xorNat_succ_shift]
        congr 1
        symm
        rw [xorNat_succ_shift, xorNat_succ_shift]
        simp only [show (0 : Nat) < 2 from by omega, show (1 : Nat) < 2 from by omega,
          ↓reduceIte, xor_false_l]
        have hlast : xorNat (N + 1) (fun k => L0 i (k + 2) && xor (L0 j (k + 1)) (L0 j (k + 3))) =
            xorNat N (fun k => L0 i (k + 2) && xor (L0 j (k + 1)) (L0 j (k + 3))) := by
          simp only [xorNat, L0_gt_zero i (N + 2) (by omega), Bool.false_and, xor_false_r]
        have hEq1 : xorNat (N + 1) (fun k => L0 i (k + 1 + 1) && xor (L0 j (k + 1)) (L0 j (k + 1 + 2))) =
            xorNat (N + 1) (fun k => L0 i (k + 2) && xor (L0 j (k + 1)) (L0 j (k + 3))) :=
          xorNat_congr (fun k _ => by rfl)
        rw [hEq1, hlast]
        apply xorNat_congr
        intro m _
        have hne : ¬ (m + 2 < 2) := by omega
        simp only [hne, ↓reduceIte]
        have h3 : m + 2 + 1 = m + 3 := by omega
        have h1 : m + 2 - 1 = m + 1 := by omega
        rw [h3, h1]
  rw [hRHS]
  cases L0 i 0 <;> cases L0 i 1 <;> cases L0 j 0 <;> cases L0 j 1 <;> cases L0 j 2 <;>
  cases xorNat N (fun m => if m < 2 then false else L0 i m && xor (L0 j (m - 1)) (L0 j (m + 1))) <;> rfl

theorem L0_gram (i j N : Nat) (hi : i < N) :
    xorNat N (fun k => L0 i k && L0 j k) = R (i + j) := by
  have hcore : ∀ i j, xorNat (i + j + 2) (fun k => L0 i k && L0 j k) = R (i + j) := by
    intro i
    induction i with
    | zero =>
      intro j
      rw [Nat.zero_add, xorNat_succ_shift]
      have hz : xorNat (j + 1) (fun k => L0 0 (k + 1) && L0 j (k + 1)) = false :=
        xorNat_false _ _ (fun _ _ => rfl)
      rw [hz, xor_false_r, L0, Bool.true_and, L0_col0]
    | succ i ih =>
      intro j
      have h1 : i + 1 + j + 2 = (i + j + 2) + 1 := by omega
      rw [h1, L0_gram_step i j (i + j + 2) (by omega)]
      have h2 : (i + j + 2) + 1 = i + (j + 1) + 2 := by omega
      rw [h2, ih (j + 1)]
      congr 1; omega
  by_cases hle : N ≤ i + j + 2
  · rw [← hcore i j]
    symm
    exact xorNat_extend hle _ (fun k hk _ => by rw [L0_gt_zero i k (by omega)]; rfl)
  · rw [← hcore i j]
    exact xorNat_extend (by omega) _ (fun k hk _ => by rw [L0_gt_zero i k (by omega)]; rfl)

/-- Hankel Gram identity for `L1`: `∑_k L1 i k * L1 j k = L1 (i + j) 0 = R (i + j + 1)`. -/
theorem L1_gram_step (i j N : Nat) (hN : i + 2 ≤ N) :
    xorNat (N + 1) (fun k => L1 (i + 1) k && L1 j k) =
    xorNat (N + 1) (fun k => L1 i k && L1 (j + 1) k) := by
  rw [xorNat_succ_shift, xorNat_succ_shift]
  have hrb := reindex_band N (L1 i) (L1 j)
    (L1_gt_zero i N (by omega)) (L1_gt_zero i (N + 1) (by omega))
  simp only [L1]
  rw [hrb]
  have hRHS : xorNat N (fun k => L1 i (k + 1) && xor (L1 j k) (L1 j (k + 2))) =
      xor (L1 i 1 && xor (L1 j 0) (L1 j 2))
          (xorNat N (fun m => if m < 2 then false else L1 i m && xor (L1 j (m - 1)) (L1 j (m + 1)))) := by
    cases N with
    | zero => omega
    | succ N =>
      cases N with
      | zero => omega
      | succ N =>
        rw [xorNat_succ_shift]
        congr 1
        symm
        rw [xorNat_succ_shift, xorNat_succ_shift]
        simp only [show (0 : Nat) < 2 from by omega, show (1 : Nat) < 2 from by omega,
          ↓reduceIte, xor_false_l]
        have hlast : xorNat (N + 1) (fun k => L1 i (k + 2) && xor (L1 j (k + 1)) (L1 j (k + 3))) =
            xorNat N (fun k => L1 i (k + 2) && xor (L1 j (k + 1)) (L1 j (k + 3))) := by
          simp only [xorNat, L1_gt_zero i (N + 2) (by omega), Bool.false_and, xor_false_r]
        have hEq1 : xorNat (N + 1) (fun k => L1 i (k + 1 + 1) && xor (L1 j (k + 1)) (L1 j (k + 1 + 2))) =
            xorNat (N + 1) (fun k => L1 i (k + 2) && xor (L1 j (k + 1)) (L1 j (k + 3))) :=
          xorNat_congr (fun k _ => by rfl)
        rw [hEq1, hlast]
        apply xorNat_congr
        intro m _
        have hne : ¬ (m + 2 < 2) := by omega
        simp only [hne, ↓reduceIte]
        have h3 : m + 2 + 1 = m + 3 := by omega
        have h1 : m + 2 - 1 = m + 1 := by omega
        rw [h3, h1]
  rw [hRHS]
  cases L1 i 0 <;> cases L1 i 1 <;> cases L1 j 0 <;> cases L1 j 1 <;> cases L1 j 2 <;>
  cases xorNat N (fun m => if m < 2 then false else L1 i m && xor (L1 j (m - 1)) (L1 j (m + 1))) <;> rfl

theorem L1_gram (i j N : Nat) (hi : i < N) :
    xorNat N (fun k => L1 i k && L1 j k) = R (i + j + 1) := by
  have hcore : ∀ i j, xorNat (i + j + 2) (fun k => L1 i k && L1 j k) = R (i + j + 1) := by
    intro i
    induction i with
    | zero =>
      intro j
      rw [Nat.zero_add, xorNat_succ_shift]
      have hz : xorNat (j + 1) (fun k => L1 0 (k + 1) && L1 j (k + 1)) = false :=
        xorNat_false _ _ (fun _ _ => rfl)
      rw [hz, xor_false_r, L1, Bool.true_and, L1_col0]
    | succ i ih =>
      intro j
      have h1 : i + 1 + j + 2 = (i + j + 2) + 1 := by omega
      rw [h1, L1_gram_step i j (i + j + 2) (by omega)]
      have h2 : (i + j + 2) + 1 = i + (j + 1) + 2 := by omega
      rw [h2, ih (j + 1)]
      congr 1; omega
  by_cases hle : N ≤ i + j + 2
  · rw [← hcore i j]
    symm
    exact xorNat_extend hle _ (fun k hk _ => by rw [L1_gt_zero i k (by omega)]; rfl)
  · rw [← hcore i j]
    exact xorNat_extend (by omega) _ (fun k hk _ => by rw [L1_gt_zero i k (by omega)]; rfl)

/-- Telescoping vector identity for `L0`: `∑_k L0 i k * [2 ∣ k] = b_{i+1}`. -/
theorem L0_dot_w (i N : Nat) (hi : i < N) :
    xorNat N (fun k => L0 i k && decide (k % 2 = 0)) = bSeq (i + 1) := by
  have htele : ∀ m (f : Nat → Bool), xorNat m (fun r => xor (f (2 * r + 1)) (f (2 * r + 3))) =
      xor (f 1) (f (2 * m + 1)) := by
    intro m f
    induction m with
    | zero => simp [xorNat]
    | succ m ih =>
      simp only [xorNat, ih]
      have h1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      rw [h1]
      cases f 1 <;> cases f (2 * m + 1) <;> cases f (2 * m + 3) <;> rfl
  cases i with
  | zero =>
    have h1 : N = 1 + (N - 1) := by omega
    rw [h1, xorNat_add]
    have hz : xorNat (N - 1) (fun k => L0 0 (1 + k) && decide ((1 + k) % 2 = 0)) = false :=
      xorNat_false _ _ (fun k _ => by rw [L0_gt_zero 0 (1 + k) (by omega)]; rfl)
    rw [hz, xor_false_r]; rfl
  | succ i =>
    -- Extend to `2 * (i + 2)` so all terms are even-paired cleanly
    have hext : xorNat N (fun k => L0 (i + 1) k && decide (k % 2 = 0)) =
        xorNat (2 * (i + 2)) (fun k => L0 (i + 1) k && decide (k % 2 = 0)) := by
      by_cases hle : N ≤ 2 * (i + 2)
      · symm; exact xorNat_extend hle _ (fun k hk _ => by rw [L0_gt_zero (i + 1) k (by omega)]; rfl)
      · exact xorNat_extend (by omega) _ (fun k hk _ => by rw [L0_gt_zero (i + 1) k (by omega)]; rfl)
    rw [hext, xorNat_two_pairs]
    have hodd : xorNat (i + 2) (fun r => L0 (i + 1) (2 * r + 1) && decide ((2 * r + 1) % 2 = 0)) = false :=
      xorNat_false _ _ (fun r _ => by
        have h : (2 * r + 1) % 2 ≠ 0 := by omega
        simp only [h, decide_false, Bool.and_false])
    rw [hodd, xor_false_r]
    have heven : xorNat (i + 2) (fun r => L0 (i + 1) (2 * r) && decide ((2 * r) % 2 = 0)) =
        xorNat (i + 2) (fun r => L0 (i + 1) (2 * r)) :=
      xorNat_congr (fun r _ => by
        have h : (2 * r) % 2 = 0 := by omega
        simp only [h, decide_true, Bool.and_true])
    rw [heven, xorNat_succ_shift]
    rw [Nat.mul_zero, L0]
    have htail : xorNat (i + 1) (fun r => L0 (i + 1) (2 * (r + 1))) =
        xorNat (i + 1) (fun r => xor (L0 i (2 * r + 1)) (L0 i (2 * r + 3))) := by
      apply xorNat_congr
      intro r _
      have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [h1, L0]
    rw [htail, htele (i + 1) (L0 i), L0_gt_zero i (2 * (i + 1) + 1) (by omega), xor_false_r]
    rw [L0_col0]
    simp only [bSeq]
    cases R i <;> cases L0 i 1 <;> rfl

/-- Telescoping vector identity for `L1`: `∑_k L1 i k = R i`. -/
theorem L1_dot_v (i N : Nat) (hi : i < N) :
    xorNat N (fun k => L1 i k) = R i := by
  have htele : ∀ m (f : Nat → Bool), xorNat m (fun k => xor (f k) (f (k + 2))) =
      xor (xor (f 0) (f 1)) (xor (f m) (f (m + 1))) := by
    intro m f
    induction m with
    | zero =>
      simp only [xorNat]
      cases f 0 <;> cases f 1 <;> rfl
    | succ m ih =>
      simp only [xorNat, ih]
      cases f 0 <;> cases f 1 <;> cases f m <;> cases f (m + 1) <;> cases f (m + 2) <;> rfl
  cases i with
  | zero =>
    have h1 : N = 1 + (N - 1) := by omega
    rw [h1, xorNat_add]
    have hz : xorNat (N - 1) (fun k => L1 0 (1 + k)) = false :=
      xorNat_false _ _ (fun k _ => L1_gt_zero 0 (1 + k) (by omega))
    rw [hz, xor_false_r, R_zero]; rfl
  | succ i =>
    have hext : xorNat N (fun k => L1 (i + 1) k) = xorNat (i + 3) (fun k => L1 (i + 1) k) := by
      by_cases hle : N ≤ i + 3
      · symm; exact xorNat_extend hle _ (fun k hk _ => L1_gt_zero (i + 1) k (by omega))
      · exact xorNat_extend (by omega) _ (fun k hk _ => L1_gt_zero (i + 1) k (by omega))
    rw [hext, xorNat_succ_shift]
    simp only [L1]
    rw [htele (i + 2) (L1 i), L1_gt_zero i (i + 2) (by omega), L1_gt_zero i (i + 3) (by omega)]
    rw [L1_col0]
    cases R (i + 1) <;> cases L1 i 1 <;> rfl

-- ============================================================================
-- Section 4: Permutations and Exact Leibniz Determinant over ℤ and F₂
-- ============================================================================

structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

theorem Perm.ext {n : Nat} {σ τ : Perm n} (h : ∀ i, σ.toFun i = τ.toFun i) : σ = τ := by
  cases σ with
  | mk f fi hl hr =>
    cases τ with
    | mk g gi gl gr =>
      have hfg : f = g := funext h
      subst hfg
      have hinv : fi = gi := funext fun y => by
        have := congrArg fi (gr y)
        rw [hl] at this
        exact this.symm
      subst hinv
      rfl

instance {n : Nat} : DecidableEq (Perm n) := fun σ τ =>
  let rec go : (k : Nat) → k ≤ n → Decidable (∀ i : Fin n, i.val < k → σ.toFun i = τ.toFun i)
    | 0, _ => isTrue (fun _ hi => absurd hi (Nat.not_lt_zero _))
    | k + 1, hk =>
      match go k (Nat.le_of_lt hk) with
      | isFalse h => isFalse (fun hall => h (fun i hi => hall i (Nat.lt_succ_of_lt hi)))
      | isTrue h =>
        if heq : σ.toFun ⟨k, hk⟩ = τ.toFun ⟨k, hk⟩ then
          isTrue (fun i hi => by
            by_cases hlt : i.val < k
            · exact h i hlt
            · have : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
              rw [this]; exact heq)
        else
          isFalse (fun hall => heq (hall ⟨k, hk⟩ (Nat.lt_succ_self k)))
  match go n (Nat.le_refl n) with
  | isTrue h => isTrue (Perm.ext (fun i => h i i.isLt))
  | isFalse h => isFalse (fun heq => h (fun i _ => by rw [heq]))

def Perm.id (n : Nat) : Perm n :=
  ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩

def Perm.symm {n : Nat} (σ : Perm n) : Perm n :=
  ⟨σ.invFun, σ.toFun, σ.right_inv, σ.left_inv⟩

def Perm.comp {n : Nat} (σ τ : Perm n) : Perm n :=
  ⟨fun i => σ.toFun (τ.toFun i),
   fun i => τ.invFun (σ.invFun i),
   fun i => by simp [σ.left_inv, τ.left_inv],
   fun i => by simp [τ.right_inv, σ.right_inv]⟩

def Perm.swap {n : Nat} (a b : Fin n) : Perm n :=
  let f : Fin n → Fin n := fun i => if i = a then b else if i = b then a else i
  have hf : ∀ i, f (f i) = i := fun i => by
    dsimp only [f]
    by_cases ha : i = a
    · rw [ha]
      by_cases hab : b = a <;> simp [hab]
    · by_cases hb : i = b
      · have hba : b ≠ a := fun h => ha (hb.trans h)
        rw [hb]; simp [hba]
      · simp [ha, hb]
  ⟨f, f, hf, hf⟩

def Perm.lift {n : Nat} (σ : Perm n) : Perm (n + 1) :=
  let f : Fin (n + 1) → Fin (n + 1) := fun i =>
    if h : i.val < n then ⟨(σ.toFun ⟨i.val, h⟩).val, Nat.lt_succ_of_lt (σ.toFun ⟨i.val, h⟩).isLt⟩
    else ⟨n, Nat.lt_succ_self n⟩
  let g : Fin (n + 1) → Fin (n + 1) := fun i =>
    if h : i.val < n then ⟨(σ.invFun ⟨i.val, h⟩).val, Nat.lt_succ_of_lt (σ.invFun ⟨i.val, h⟩).isLt⟩
    else ⟨n, Nat.lt_succ_self n⟩
  ⟨f, g,
   fun i => by
     dsimp only [f, g]
     by_cases h : i.val < n
     · simp only [h, ↓reduceDIte, (σ.toFun ⟨i.val, h⟩).isLt]
       apply Fin.ext
       have := congrArg Fin.val (σ.left_inv ⟨i.val, h⟩)
       exact this
     · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
       subst hi
       simp [Nat.lt_irrefl],
   fun i => by
     dsimp only [f, g]
     by_cases h : i.val < n
     · simp only [h, ↓reduceDIte, (σ.invFun ⟨i.val, h⟩).isLt]
       apply Fin.ext
       have := congrArg Fin.val (σ.right_inv ⟨i.val, h⟩)
       exact this
     · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
       subst hi
       simp [Nat.lt_irrefl]⟩

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨n, Nat.lt_succ_self n⟩ :: (finList n).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [finList, List.mem_cons, List.mem_map]
    by_cases h : i.val = n
    · left; exact Fin.ext h
    · right
      refine ⟨⟨i.val, by omega⟩, ih ⟨i.val, by omega⟩, Fin.ext rfl⟩

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    exact h.1 (hf y x heq ▸ hy)

theorem nodup_flatMap_aux {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [List.flatMap_cons, List.nodup_append]
    have hnd_a := (List.nodup_cons.mp hnd).1
    have hnd_as := (List.nodup_cons.mp hnd).2
    refine ⟨hf a (List.mem_cons_self ..), ?_, ?_⟩
    · exact ih hnd_as
        (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc)
    · intro x hxa y hyb heq
      subst heq
      rcases List.mem_flatMap.mp hyb with ⟨b, hb, hxb⟩
      have hne : a ≠ b := fun h => hnd_a (h ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hne x hxa hxb

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    simp only [finList, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
      have := congrArg Fin.val hj
      dsimp only at this
      omega
    · exact nodup_map_inj (f := fun i : Fin n => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)))
        (fun a b hab => Fin.ext (congrArg (@Fin.val (n + 1)) hab)) ih

/-- Complete duplicate-free enumeration of all `n!` permutations of `Fin n`. -/
def allPerms : (n : Nat) → List (Perm n)
  | 0 => [Perm.id 0]
  | n + 1 =>
    (finList (n + 1)).flatMap fun k =>
      (allPerms n).map fun σ => (Perm.swap k ⟨n, Nat.lt_succ_self n⟩).comp (Perm.lift σ)

theorem allPerms_complete {n : Nat} (τ : Perm n) : τ ∈ allPerms n := by
  induction n with
  | zero =>
    simp only [allPerms, List.mem_singleton]
    exact Perm.ext (fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [allPerms, List.mem_flatMap, List.mem_map]
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let k : Fin (n + 1) := τ.toFun last
    let ρ : Perm (n + 1) := (Perm.swap k last).comp τ
    have hρ_last : ρ.toFun last = last := by
      dsimp only [ρ, Perm.comp, Perm.swap, k]
      simp
    have hρ_inv_last : ρ.invFun last = last := by
      have := congrArg ρ.invFun hρ_last
      rw [ρ.left_inv] at this
      exact this.symm
    have hρ_lt : ∀ i : Fin n, (ρ.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
      intro i
      by_cases hlt : (ρ.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n
      · exact hlt
      · exfalso
        have heq : ρ.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = last := Fin.ext (by dsimp only [last]; omega)
        have := congrArg ρ.invFun heq
        rw [ρ.left_inv, hρ_inv_last] at this
        have := congrArg Fin.val this
        dsimp only [last] at this
        omega
    have hρ_inv_lt : ∀ i : Fin n, (ρ.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
      intro i
      by_cases hlt : (ρ.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n
      · exact hlt
      · exfalso
        have heq : ρ.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = last := Fin.ext (by dsimp only [last]; omega)
        have := congrArg ρ.toFun heq
        rw [ρ.right_inv, hρ_last] at this
        have := congrArg Fin.val this
        dsimp only [last] at this
        omega
    let σ : Perm n :=
      ⟨fun i => ⟨(ρ.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hρ_lt i⟩,
       fun i => ⟨(ρ.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hρ_inv_lt i⟩,
       fun i => Fin.ext (by
         have := congrArg Fin.val (ρ.left_inv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
         exact this),
       fun i => Fin.ext (by
         have := congrArg Fin.val (ρ.right_inv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
         exact this)⟩
    refine ⟨k, mem_finList k, σ, ih σ, ?_⟩
    apply Perm.ext
    intro i
    have hlift : (Perm.lift σ).toFun i = ρ.toFun i := by
      dsimp only [Perm.lift, σ]
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]
      · have hil : i = last := Fin.ext (by dsimp only [last]; omega)
        subst hil
        simp only [last, Nat.lt_irrefl, ↓reduceDIte]
        exact hρ_last.symm
    dsimp only [Perm.comp]
    rw [hlift]
    dsimp only [ρ, Perm.comp]
    exact (Perm.swap k last).left_inv (τ.toFun i)

theorem allPerms_nodup (n : Nat) : (allPerms n).Nodup := by
  induction n with
  | zero => simp [allPerms]
  | succ n ih =>
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hinj : ∀ k₁ k₂ : Fin (n + 1), ∀ σ₁ σ₂ : Perm n,
        (Perm.swap k₁ last).comp (Perm.lift σ₁) = (Perm.swap k₂ last).comp (Perm.lift σ₂) →
        k₁ = k₂ ∧ σ₁ = σ₂ := by
      intro k₁ k₂ σ₁ σ₂ heq
      have hk : k₁ = k₂ := by
        have h1 := congrArg (fun π => π.toFun last) heq
        dsimp only [Perm.comp, Perm.lift, Perm.swap, last] at h1
        simp only [Nat.lt_irrefl, ↓reduceDIte] at h1
        by_cases h1l : last = k₁ <;> by_cases h2l : last = k₂ <;> simp_all
      subst hk
      refine ⟨rfl, Perm.ext fun i => ?_⟩
      have h2 := congrArg (fun π => (Perm.swap k₁ last).invFun (π.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) heq
      dsimp only [Perm.comp] at h2
      rw [(Perm.swap k₁ last).left_inv, (Perm.swap k₁ last).left_inv] at h2
      dsimp only [Perm.lift] at h2
      simp only [i.isLt, ↓reduceDIte] at h2
      have h3 : (σ₁.toFun ⟨i.val, i.isLt⟩).val = (σ₂.toFun ⟨i.val, i.isLt⟩).val :=
        @congrArg (Fin (n + 1)) Nat _ _ Fin.val h2
      exact Fin.ext h3
    rw [allPerms]
    apply nodup_flatMap_aux (nodup_finList (n + 1))
    · intro k _
      exact nodup_map_inj (fun σ₁ σ₂ h => (hinj k k σ₁ σ₂ h).2) ih
    · intro k₁ _ k₂ _ hne x hx₁ hx₂
      rcases List.mem_map.mp hx₁ with ⟨σ₁, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨σ₂, _, h2⟩
      exact hne (hinj k₂ k₁ σ₂ σ₁ h2).1.symm

/-- Inversion count of a permutation (defines exact Leibniz sign `(-1)^invCount`). -/
def invCount {n : Nat} (σ : Perm n) : Nat :=
  let rec outer : Nat → Nat
    | 0 => 0
    | i + 1 =>
      let rec inner : Nat → Nat
        | 0 => 0
        | j + 1 =>
          inner j + if h : i < n ∧ j < n then
            if i < j ∧ (σ.toFun ⟨j, h.2⟩).val < (σ.toFun ⟨i, h.1⟩).val then 1 else 0
          else 0
      outer i + inner n
  outer n

def permSign {n : Nat} (σ : Perm n) : Int :=
  if invCount σ % 2 = 0 then 1 else -1

theorem oddInt_permSign {n : Nat} (σ : Perm n) : oddInt (permSign σ) = true := by
  unfold permSign
  split <;> rfl

def sumListInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumListInt xs f

def xorList {α : Type} : List α → (α → Bool) → Bool
  | [], _ => false
  | x :: xs, f => xor (f x) (xorList xs f)

theorem oddInt_sumListInt {α : Type} (l : List α) (f : α → Int) :
    oddInt (sumListInt l f) = xorList l (fun x => oddInt (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt, xorList, oddInt_add, ih]

/-- Exact integer Leibniz determinant of an `n × n` matrix over `ℤ`. -/
def detInt {n : Nat} (M : Fin n → Fin n → Int) : Int :=
  sumListInt (allPerms n) fun σ =>
    permSign σ * prodInt n (fun i => if h : i < n then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1)

/-- Exact mod-2 Leibniz determinant of an `n × n` matrix over `F₂`. -/
def detBool {n : Nat} (M : Fin n → Fin n → Bool) : Bool :=
  xorList (allPerms n) fun σ =>
    andNat n (fun i => if h : i < n then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else true)

theorem oddInt_detInt {n : Nat} (M : Fin n → Fin n → Int) :
    oddInt (detInt M) = detBool (fun i j => oddInt (M i j)) := by
  unfold detInt detBool
  rw [oddInt_sumListInt]
  have hcongr : ∀ {α : Type} (l : List α) (f g : α → Bool), (∀ x, f x = g x) →
      xorList l f = xorList l g := by
    intro α l f g h
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [xorList, h x, ih]
  apply hcongr
  intro σ
  rw [oddInt_mul, oddInt_permSign, Bool.true_and, oddInt_prodInt]
  have hand : ∀ (k : Nat) (f g : Nat → Bool), (∀ i < k, f i = g i) → andNat k f = andNat k g := by
    intro k f g h
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [andNat, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
  apply hand
  intro i hi
  simp [hi]

-- ============================================================================
-- Section 5: General List-Xor Lemmas & Core Properties of `detBool`
-- ============================================================================

theorem xorList_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    xorList l f = xorList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorList, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem xorList_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorList l (fun x => xor (f x) (g x)) = xor (xorList l f) (xorList l g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorList, ih]
    cases f x <;> cases g x <;> cases xorList xs f <;> cases xorList xs g <;> rfl

theorem xorList_false {α : Type} (l : List α) (f : α → Bool) (h : ∀ x ∈ l, f x = false) :
    xorList l f = false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorList, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy)), xor_false_l]

theorem xorList_erase {α : Type} [DecidableEq α] {l : List α} {a : α} (ha : a ∈ l) (f : α → Bool) :
    xorList l f = xor (f a) (xorList (l.erase a) f) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hax : x = a
    · subst hax
      simp [List.erase_cons_head, xorList]
    · have hne : (x == a) = false := beq_false_of_ne hax
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl hax
        · exact hmem
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, xorList, ih ha']
      cases f x <;> cases f a <;> cases xorList (xs.erase a) f <;> rfl

theorem xorList_perm_eq {α : Type} [DecidableEq α] (l₁ l₂ : List α) (f : α → Bool)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    xorList l₁ f = xorList l₂ f := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y _ => exact absurd ((hmem y).mpr (List.mem_cons_self ..)) (by simp)
  | cons x xs ih =>
    have hx2 : x ∈ l₂ := (hmem x).mp (List.mem_cons_self ..)
    rw [xorList, xorList_erase hx2]
    congr 1
    have hnd1 := (List.nodup_cons.mp h1).2
    have hx_not_xs := (List.nodup_cons.mp h1).1
    have hnd2 : (l₂.erase x).Nodup := h2.erase x
    apply ih (l₂.erase x) hnd1 hnd2
    intro y
    constructor
    · intro hy
      have hne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr ((hmem y).mp (List.mem_cons_of_mem x hy))
    · intro hy
      have hne : y ≠ x := fun h => by
        subst h
        exact (List.Nodup.not_mem_erase h2) hy
      have hy2 : y ∈ l₂ := List.mem_of_mem_erase hy
      rcases List.mem_cons.mp ((hmem y).mpr hy2) with rfl | hxs
      · exact absurd rfl hne
      · exact hxs

theorem xorList_reindex {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (hfull : ∀ x, x ∈ l) (φ ψ : α → α) (hl : ∀ x, ψ (φ x) = x) (hr : ∀ x, φ (ψ x) = x)
    (f : α → Bool) :
    xorList l (fun x => f (φ x)) = xorList l f := by
  have hmap : xorList l (fun x => f (φ x)) = xorList (l.map φ) f := by
    clear hnd hfull
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, xorList, ih]
  rw [hmap]
  apply xorList_perm_eq (l.map φ) l f
  · exact nodup_map_inj (fun a b h => by have := congrArg ψ h; rw [hl, hl] at this; exact this) hnd
  · exact hnd
  · intro y
    constructor
    · intro _; exact hfull y
    · intro _; exact List.mem_map.mpr ⟨ψ y, hfull (ψ y), hr y⟩

theorem xorList_involution_zero {α : Type} [DecidableEq α] (l : List α) (f : α → Bool)
    (τ : α → α) (hinv : ∀ x, τ (τ x) = x) (hne : ∀ x, τ x ≠ x) (hval : ∀ x, f (τ x) = f x)
    (hnd : l.Nodup) (hclosed : ∀ x, x ∈ l → τ x ∈ l) :
    xorList l f = false := by
  suffices ∀ k (l : List α), l.length ≤ k → l.Nodup → (∀ x, x ∈ l → τ x ∈ l) → xorList l f = false from
    this l.length l (Nat.le_refl _) hnd hclosed
  intro k
  induction k with
  | zero =>
    intro l hlen _ _
    cases l with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro l hlen hnd hcl
    cases l with
    | nil => rfl
    | cons x xs =>
      have hnd_xs := (List.nodup_cons.mp hnd).2
      have hx_not_xs := (List.nodup_cons.mp hnd).1
      have hτx_in : τ x ∈ x :: xs := hcl x (List.mem_cons_self ..)
      have hτx_xs : τ x ∈ xs := by
        rcases List.mem_cons.mp hτx_in with h | h
        · exact absurd h (hne x)
        · exact h
      rw [xorList, xorList_erase hτx_xs, hval x]
      have hcancel : xor (f x) (xor (f x) (xorList (xs.erase (τ x)) f)) =
          xorList (xs.erase (τ x)) f := by
        cases f x <;> cases xorList (xs.erase (τ x)) f <;> rfl
      rw [hcancel]
      have hlen' : (xs.erase (τ x)).length ≤ k := by
        have := List.length_erase_of_mem hτx_xs
        simp at hlen
        omega
      apply ih (xs.erase (τ x)) hlen' (hnd_xs.erase (τ x))
      intro y hy
      have hy_ne_τx : y ≠ τ x := fun h => by
        subst h
        exact (List.Nodup.not_mem_erase hnd_xs) hy
      have hy_xs : y ∈ xs := List.mem_of_mem_erase hy
      have hy_ne_x : y ≠ x := fun h => hx_not_xs (h ▸ hy_xs)
      have hτy_in : τ y ∈ x :: xs := hcl y (List.mem_cons_of_mem x hy_xs)
      have hτy_ne_x : τ y ≠ x := fun h => hy_ne_τx (by rw [← h, hinv])
      have hτy_xs : τ y ∈ xs := by
        rcases List.mem_cons.mp hτy_in with h | h
        · exact absurd h hτy_ne_x
        · exact h
      have hτy_ne_τx : τ y ≠ τ x := fun h => hy_ne_x (by have := congrArg τ h; rw [hinv, hinv] at this; exact this)
      exact (List.mem_erase_of_ne hτy_ne_τx).mpr hτy_xs

/-- Helper: `andNat n g` depends only on `g` on `Fin n` and commutes with permutation of indices. -/
theorem andNat_eq_true_iff (n : Nat) (f : Nat → Bool) :
    andNat n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [andNat]
  | succ n ih =>
    simp only [andNat, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hlt : i < n
      · exact h1 i hlt
      · have : i = n := by omega
        subst this; exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

theorem andNat_perm {n : Nat} (π : Perm n) (f : Fin n → Bool) :
    andNat n (fun i => if h : i < n then f (π.toFun ⟨i, h⟩) else true) =
    andNat n (fun i => if h : i < n then f ⟨i, h⟩ else true) := by
  apply Bool.eq_iff_iff.mpr
  rw [andNat_eq_true_iff, andNat_eq_true_iff]
  constructor
  · intro h i hi
    have h1 := h (π.invFun ⟨i, hi⟩).val (π.invFun ⟨i, hi⟩).isLt
    simp only [(π.invFun ⟨i, hi⟩).isLt, ↓reduceDIte, π.right_inv] at h1
    simp [hi, h1]
  · intro h i hi
    have h1 := h (π.toFun ⟨i, hi⟩).val (π.toFun ⟨i, hi⟩).isLt
    simp only [(π.toFun ⟨i, hi⟩).isLt, ↓reduceDIte] at h1
    simp [hi, h1]

theorem andNat_replace_row {n : Nat} (r : Fin n) (f g : Fin n → Bool)
    (hother : ∀ i : Fin n, i ≠ r → f i = g i) :
    andNat n (fun i => if h : i < n then f ⟨i, h⟩ else true) =
    (f r && andNat n (fun i => if h : i < n then if ⟨i, h⟩ = r then true else g ⟨i, h⟩ else true)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, andNat_eq_true_iff]
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have := h r.val r.isLt; simp [r.isLt] at this; exact this
    · by_cases hir : (⟨i, hi⟩ : Fin n) = r
      · simp [hi, hir]
      · have := h i hi; simp [hi] at this; simp [hi, hir, ← hother ⟨i, hi⟩ hir, this]
  · rintro ⟨hr, hrest⟩ i hi
    by_cases hir : (⟨i, hi⟩ : Fin n) = r
    · simp [hi, hir, hr]
    · have := hrest i hi; simp [hi, hir] at this; simp [hi, hother ⟨i, hi⟩ hir, this]

/-- Property 1: `detBool` is linear (with respect to `xor`) in any single row `r`. -/
theorem detBool_row_xor {n : Nat} (M : Fin n → Fin n → Bool) (r : Fin n) (u v : Fin n → Bool) :
    detBool (fun i j => if i = r then xor (u j) (v j) else M i j) =
    xor (detBool (fun i j => if i = r then u j else M i j))
        (detBool (fun i j => if i = r then v j else M i j)) := by
  unfold detBool
  rw [← xorList_xor]
  apply xorList_congr
  intro σ _
  let rest := andNat n (fun i => if h : i < n then if ⟨i, h⟩ = r then true else M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else true)
  have h1 := andNat_replace_row r
    (fun i => (if i = r then xor (u (σ.toFun i)) (v (σ.toFun i)) else M i (σ.toFun i)))
    (fun i => M i (σ.toFun i)) (fun i hne => by simp [hne])
  have h2 := andNat_replace_row r
    (fun i => (if i = r then u (σ.toFun i) else M i (σ.toFun i)))
    (fun i => M i (σ.toFun i)) (fun i hne => by simp [hne])
  have h3 := andNat_replace_row r
    (fun i => (if i = r then v (σ.toFun i) else M i (σ.toFun i)))
    (fun i => M i (σ.toFun i)) (fun i hne => by simp [hne])
  simp only [↓reduceIte] at h1 h2 h3
  rw [h1, h2, h3, and_xor_l]

/-- Property 2: `detBool` vanishes whenever two distinct rows are identical. -/
theorem detBool_eq_rows {n : Nat} (M : Fin n → Fin n → Bool) (r₁ r₂ : Fin n)
    (hne : r₁ ≠ r₂) (hrow : ∀ j, M r₁ j = M r₂ j) :
    detBool M = false := by
  unfold detBool
  let τ : Perm n → Perm n := fun σ => σ.comp (Perm.swap r₁ r₂)
  apply xorList_involution_zero (allPerms n) _ τ
  · intro σ
    apply Perm.ext; intro i
    dsimp only [τ, Perm.comp]
    have hsw : (Perm.swap r₁ r₂).toFun ((Perm.swap r₁ r₂).toFun i) = i :=
      (Perm.swap r₁ r₂).left_inv i
    exact congrArg σ.toFun hsw
  · intro σ heq
    have h1 := congrArg (fun π => π.toFun r₁) heq
    dsimp only [τ, Perm.comp, Perm.swap] at h1
    simp only [↓reduceIte] at h1
    have h2 := congrArg σ.invFun h1
    rw [σ.left_inv, σ.left_inv] at h2
    exact hne h2.symm
  · intro σ
    have hsw : ∀ i : Fin n, M i (σ.toFun ((Perm.swap r₁ r₂).toFun i)) =
        M ((Perm.swap r₁ r₂).toFun i) (σ.toFun ((Perm.swap r₁ r₂).toFun i)) := by
      intro i
      dsimp only [Perm.swap]
      by_cases h1 : i = r₁
      · subst h1; simp [hrow]
      · by_cases h2 : i = r₂
        · subst h2; simp [h1, hrow]
        · simp [h1, h2]
    have hcongr : andNat n (fun i => if h : i < n then M ⟨i, h⟩ ((τ σ).toFun ⟨i, h⟩) else true) =
        andNat n (fun i => if h : i < n then M ((Perm.swap r₁ r₂).toFun ⟨i, h⟩) (σ.toFun ((Perm.swap r₁ r₂).toFun ⟨i, h⟩)) else true) := by
      apply Bool.eq_iff_iff.mpr
      rw [andNat_eq_true_iff, andNat_eq_true_iff]
      constructor <;> (intro h i hi; have := h i hi; simp [hi, τ, Perm.comp, hsw] at this ⊢; exact this)
    rw [hcongr]
    exact andNat_perm (Perm.swap r₁ r₂) (fun i => M i (σ.toFun i))
  · exact allPerms_nodup n
  · intro x _; exact allPerms_complete _

/-- Property 3: Adding row `r₂` to row `r₁` (`r₁ ≠ r₂`) preserves `detBool`. -/
theorem detBool_add_row {n : Nat} (M : Fin n → Fin n → Bool) (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) :
    detBool (fun i j => if i = r₁ then xor (M r₁ j) (M r₂ j) else M i j) = detBool M := by
  rw [detBool_row_xor]
  have h1 : (fun i j => if i = r₁ then M r₁ j else M i j) = M := by
    funext i j; by_cases h : i = r₁ <;> simp [h]
  have h2 : detBool (fun i j => if i = r₁ then M r₂ j else M i j) = false :=
    detBool_eq_rows _ r₁ r₂ hne (fun j => by simp [hne.symm])
  rw [h1, h2, xor_false_r]

/-- Property 4: Transpose invariance `detBool M^T = detBool M`. -/
theorem detBool_transpose {n : Nat} (M : Fin n → Fin n → Bool) :
    detBool (fun i j => M j i) = detBool M := by
  unfold detBool
  rw [← xorList_reindex (allPerms n) (allPerms_nodup n) allPerms_complete
      Perm.symm Perm.symm (fun σ => Perm.ext fun i => rfl) (fun σ => Perm.ext fun i => rfl)]
  apply xorList_congr
  intro σ _
  dsimp only [Perm.symm]
  have h := andNat_perm σ.symm (fun i => M i (σ.toFun i))
  have h1 : andNat n (fun i => if h : i < n then M (σ.invFun ⟨i, h⟩) (σ.toFun (σ.invFun ⟨i, h⟩)) else true) =
      andNat n (fun i => if h : i < n then M (σ.invFun ⟨i, h⟩) ⟨i, h⟩ else true) := by
    apply Bool.eq_iff_iff.mpr
    rw [andNat_eq_true_iff, andNat_eq_true_iff]
    constructor <;> (intro h0 i hi; have := h0 i hi; simp [hi, σ.right_inv] at this ⊢; exact this)
  rw [← h1]
  exact h

/-- Property 5: Simultaneous row/col permutation `detBool (P M P^T) = detBool M`. -/
theorem detBool_perm_rows {n : Nat} (M : Fin n → Fin n → Bool) (π : Perm n) :
    detBool (fun i j => M (π.toFun i) j) = detBool M := by
  unfold detBool
  rw [← xorList_reindex (allPerms n) (allPerms_nodup n) allPerms_complete
      (fun σ => σ.comp π) (fun σ => σ.comp π.symm)
      (fun σ => Perm.ext fun i => by simp [Perm.comp, Perm.symm, π.right_inv])
      (fun σ => Perm.ext fun i => by simp [Perm.comp, Perm.symm, π.left_inv])]
  apply xorList_congr
  intro σ _
  exact andNat_perm π (fun i => M i (σ.toFun i))

theorem detBool_conj {n : Nat} (M : Fin n → Fin n → Bool) (π : Perm n) :
    detBool (fun i j => M (π.toFun i) (π.toFun j)) = detBool M := by
  rw [detBool_perm_rows (fun i j => M i (π.toFun j)) π]
  rw [← detBool_transpose, detBool_perm_rows (fun i j => M j i) π, detBool_transpose]

/-- Matrix multiplication over `F₂`. -/
def matMulBool {n : Nat} (A B : Fin n → Fin n → Bool) (i j : Fin n) : Bool :=
  xorNat n (fun k => if h : k < n then A i ⟨k, h⟩ && B ⟨k, h⟩ j else false)

/-- Adding `c` times row `r₂` to row `r₁` (`r₁ ≠ r₂`) preserves `detBool`. -/
theorem detBool_add_scaled_row {n : Nat} (M : Fin n → Fin n → Bool)
    (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) (c : Bool) :
    detBool (fun i j => if i = r₁ then xor (M r₁ j) (c && M r₂ j) else M i j) = detBool M := by
  cases c with
  | false =>
    have h : (fun i j => if i = r₁ then xor (M r₁ j) (false && M r₂ j) else M i j) = M := by
      funext i j; by_cases hi : i = r₁ <;> simp [hi]
    rw [h]
  | true =>
    simpa using detBool_add_row M r₁ r₂ hne

/-- Adding a linear combination of rows `j < r` to row `r` preserves `detBool`. -/
theorem detBool_add_rows_lt {n : Nat} (M : Fin n → Fin n → Bool) (r : Fin n) (c : Nat → Bool)
    (m : Nat) (hm : m ≤ r.val) :
    detBool (fun i j => if i = r then
        xor (M r j) (xorNat m (fun k => if h : k < n then c k && M ⟨k, h⟩ j else false))
      else M i j) = detBool M := by
  induction m with
  | zero =>
    have h : (fun i j => if i = r then xor (M r j) (xorNat 0 (fun k => if h : k < n then c k && M ⟨k, h⟩ j else false)) else M i j) = M := by
      funext i j; by_cases hi : i = r <;> simp [hi, xorNat]
    rw [h]
  | succ m ih =>
    have hlt : m < n := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm) (Nat.le_of_lt r.isLt)
    have hne : r ≠ ⟨m, hlt⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    let M' : Fin n → Fin n → Bool := fun i j =>
      if i = r then xor (M r j) (xorNat m (fun k => if h : k < n then c k && M ⟨k, h⟩ j else false))
      else M i j
    have hstep := detBool_add_scaled_row M' r ⟨m, hlt⟩ hne (c m)
    have heq : (fun i j => if i = r then xor (M' r j) (c m && M' ⟨m, hlt⟩ j) else M' i j) =
        (fun i j => if i = r then xor (M r j) (xorNat (m + 1) (fun k => if h : k < n then c k && M ⟨k, h⟩ j else false)) else M i j) := by
      funext i j
      by_cases hi : i = r
      · subst hi
        simp only [M', ↓reduceIte, hne.symm, xorNat, hlt, ↓reduceDIte, xor_assoc_b]
      · simp [M', hi]
    rw [← heq, hstep]
    exact ih (Nat.le_of_lt hm)

/-- Adding a linear combination of rows `j > r` to row `r` preserves `detBool`. -/
theorem detBool_add_rows_gt {n : Nat} (M : Fin n → Fin n → Bool) (r : Fin n) (c : Nat → Bool)
    (d : Nat) (hd : r.val + 1 + d ≤ n) :
    detBool (fun i j => if i = r then
        xor (M r j) (xorNat d (fun t => if h : r.val + 1 + t < n then c (r.val + 1 + t) && M ⟨r.val + 1 + t, h⟩ j else false))
      else M i j) = detBool M := by
  induction d with
  | zero =>
    have h : (fun i j => if i = r then xor (M r j) (xorNat 0 (fun t => if h : r.val + 1 + t < n then c (r.val + 1 + t) && M ⟨r.val + 1 + t, h⟩ j else false)) else M i j) = M := by
      funext i j; by_cases hi : i = r <;> simp [hi, xorNat]
    rw [h]
  | succ d ih =>
    have hlt : r.val + 1 + d < n := by omega
    have hne : r ≠ ⟨r.val + 1 + d, hlt⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    let M' : Fin n → Fin n → Bool := fun i j =>
      if i = r then
        xor (M r j) (xorNat d (fun t => if h : r.val + 1 + t < n then c (r.val + 1 + t) && M ⟨r.val + 1 + t, h⟩ j else false))
      else M i j
    have hstep := detBool_add_scaled_row M' r ⟨r.val + 1 + d, hlt⟩ hne (c (r.val + 1 + d))
    have heq : (fun i j => if i = r then xor (M' r j) (c (r.val + 1 + d) && M' ⟨r.val + 1 + d, hlt⟩ j) else M' i j) =
        (fun i j => if i = r then xor (M r j) (xorNat (d + 1) (fun t => if h : r.val + 1 + t < n then c (r.val + 1 + t) && M ⟨r.val + 1 + t, h⟩ j else false)) else M i j) := by
      funext i j
      by_cases hi : i = r
      · subst hi
        simp only [M', ↓reduceIte, hne.symm, xorNat, hlt, ↓reduceDIte, xor_assoc_b]
      · simp [M', hi]
    rw [← heq, hstep]
    exact ih (by omega)

/-- Property 6: Left-multiplication by ANY unit lower-triangular matrix preserves `detBool`. -/
theorem detBool_mul_unitLower {n : Nat} (L M : Fin n → Fin n → Bool)
    (hdiag : ∀ i, L i i = true) (hlo : ∀ i j : Fin n, i.val < j.val → L i j = false) :
    detBool (matMulBool L M) = detBool M := by
  -- Transform rows from `n - 1` down to `0`: `stepMat s` has rows `≥ s` transformed to `L * M` and rows `< s` equal to `M`.
  let stepMat (s : Nat) (i j : Fin n) : Bool :=
    if s ≤ i.val then matMulBool L M i j else M i j
  have hinv : ∀ s ≤ n, detBool (stepMat s) = detBool M := by
    intro s hs
    have hdesc : ∀ d (s : Nat), s + d = n → detBool (stepMat s) = detBool M := by
      intro d
      induction d with
      | zero =>
        intro s hsn
        have heq : stepMat s = M := by
          funext i j; dsimp only [stepMat]
          have : ¬ (s ≤ i.val) := by omega
          simp [this]
        rw [heq]
      | succ d ih =>
        intro s hsn
        have hslt : s < n := by omega
        let r : Fin n := ⟨s, hslt⟩
        have hprev := ih (s + 1) (by omega)
        rw [← hprev]
        have hstep := detBool_add_rows_lt (stepMat (s + 1)) r
          (fun k => if h : k < n then L r ⟨k, h⟩ else false) s (Nat.le_refl s)
        rw [← hstep]
        congr 1
        funext i j
        by_cases hir : i = r
        · subst hir
          simp only [↓reduceIte, stepMat, show s ≤ r.val from Nat.le_refl s,
            show ¬ (s + 1 ≤ r.val) from by dsimp only [r]; omega]
          unfold matMulBool
          have hsplit : n = (s + 1) + (n - (s + 1)) := by omega
          rw [xorNat_split hsplit]
          have hhi : xorNat (n - (s + 1)) (fun t =>
              if h : (s + 1) + t < n then L r ⟨(s + 1) + t, h⟩ && M ⟨(s + 1) + t, h⟩ j else false) = false :=
            xorNat_false _ _ (fun t ht => by
              have hlt : (s + 1) + t < n := by omega
              simp only [hlt, ↓reduceDIte, hlo r ⟨(s + 1) + t, hlt⟩ (by simp [r]; omega), Bool.false_and])
          rw [hhi, xor_false_r, xorNat]
          simp only [hslt, ↓reduceDIte, show (⟨s, hslt⟩ : Fin n) = r from rfl, hdiag r, Bool.true_and]
          rw [xor_comm_b]
          congr 1
          apply xorNat_congr
          intro k hk
          have hklt : k < n := by omega
          have hns : ¬ (s + 1 ≤ k) := by omega
          simp [hklt, hns]
        · have hiff : (s ≤ i.val) ↔ (s + 1 ≤ i.val) := by
            have hne : i.val ≠ s := fun h => hir (Fin.ext h)
            omega
          simp only [hir, ↓reduceIte, stepMat]
          by_cases h : s ≤ i.val
          · simp [h, hiff.mp h]
          · simp [h, show ¬ (s + 1 ≤ i.val) from fun h' => h (hiff.mpr h')]
    exact hdesc (n - s) s (by omega)
  have h0 : stepMat 0 = matMulBool L M := by
    funext i j; simp [stepMat]
  rw [← h0]
  exact hinv 0 (Nat.zero_le n)

/-- Property 7: Left-multiplication by ANY unit upper-triangular matrix preserves `detBool`. -/
theorem detBool_mul_unitUpper {n : Nat} (U M : Fin n → Fin n → Bool)
    (hdiag : ∀ i, U i i = true) (hup : ∀ i j : Fin n, j.val < i.val → U i j = false) :
    detBool (matMulBool U M) = detBool M := by
  let stepMat (s : Nat) (i j : Fin n) : Bool :=
    if i.val < s then matMulBool U M i j else M i j
  have hinv : ∀ s ≤ n, detBool (stepMat s) = detBool M := by
    intro s
    induction s with
    | zero =>
      intro _
      have heq : stepMat 0 = M := by funext i j; simp [stepMat]
      rw [heq]
    | succ s ih =>
      intro hsn
      have hslt : s < n := by omega
      let r : Fin n := ⟨s, hslt⟩
      rw [← ih (Nat.le_of_lt hsn)]
      have hstep := detBool_add_rows_gt (stepMat s) r
        (fun k => if h : k < n then U r ⟨k, h⟩ else false) (n - (s + 1)) (by simp [r]; omega)
      rw [← hstep]
      congr 1
      funext i j
      by_cases hir : i = r
      · subst hir
        simp only [↓reduceIte, stepMat, show r.val < s + 1 from by simp [r],
          show ¬ (r.val < s) from by simp [r]]
        unfold matMulBool
        have hsplit : n = (s + 1) + (n - (s + 1)) := by omega
        rw [xorNat_split hsplit, xorNat]
        have hlo : xorNat s (fun k => if h : k < n then U r ⟨k, h⟩ && M ⟨k, h⟩ j else false) = false :=
          xorNat_false _ _ (fun k hk => by
            have hklt : k < n := by omega
            simp only [hklt, ↓reduceDIte, hup r ⟨k, hklt⟩ (by simp [r]; exact hk), Bool.false_and])
        rw [hlo, xor_false_l]
        simp only [hslt, ↓reduceDIte, show (⟨s, hslt⟩ : Fin n) = r from rfl, hdiag r, Bool.true_and]
        congr 1
        apply xorNat_congr
        intro t ht
        have hlt : s + 1 + t < n := by omega
        have hns : ¬ (s + 1 + t < s) := by omega
        simp [r, hlt, hns]
      · have hiff : (i.val < s + 1) ↔ (i.val < s) := by
          have hne : i.val ≠ s := fun h => hir (Fin.ext h)
          omega
        simp only [hir, ↓reduceIte, stepMat]
        by_cases h : i.val < s
        · simp [h, hiff.mpr h]
        · simp [h, show ¬ (i.val < s + 1) from fun h' => h (hiff.mp h')]
  have hn : stepMat n = matMulBool U M := by
    funext i j; simp [stepMat, i.isLt]
  rw [← hn]
  exact hinv n (Nat.le_refl n)

/-- Right-multiplication congruence `A * M * A^T` for unit lower-triangular `A`. -/
theorem detBool_congr_unitLower {n : Nat} (L M : Fin n → Fin n → Bool)
    (hdiag : ∀ i, L i i = true) (hlo : ∀ i j : Fin n, i.val < j.val → L i j = false) :
    detBool (matMulBool (matMulBool L M) (fun i j => L j i)) = detBool M := by
  have htr : (fun i j => matMulBool (matMulBool L M) (fun a b => L b a) j i) =
      matMulBool L (fun i j => matMulBool L M j i) := by
    funext i j
    unfold matMulBool
    apply xorNat_congr
    intro k hk
    simp [hk, Bool.and_comm]
  rw [← detBool_transpose, htr, detBool_mul_unitLower L _ hdiag hlo, detBool_transpose,
    detBool_mul_unitLower L M hdiag hlo]

/-- Right-multiplication congruence `U * M * U^T` for unit upper-triangular `U`. -/
theorem detBool_congr_unitUpper {n : Nat} (U M : Fin n → Fin n → Bool)
    (hdiag : ∀ i, U i i = true) (hup : ∀ i j : Fin n, j.val < i.val → U i j = false) :
    detBool (matMulBool (matMulBool U M) (fun i j => U j i)) = detBool M := by
  have htr : (fun i j => matMulBool (matMulBool U M) (fun a b => U b a) j i) =
      matMulBool U (fun i j => matMulBool U M j i) := by
    funext i j
    unfold matMulBool
    apply xorNat_congr
    intro k hk
    simp [hk, Bool.and_comm]
  rw [← detBool_transpose, htr, detBool_mul_unitUpper U _ hdiag hup, detBool_transpose,
    detBool_mul_unitUpper U M hdiag hup]

-- ============================================================================
-- Section 6: Exact F₂ Congruence Factorization of the Hankel Matrix H_n
-- ============================================================================

/-- The `(n+1) × (n+1)` integer Hankel matrix of a sequence `a`. -/
def hankelMat (a : Nat → Int) (n : Nat) (i j : Fin (n + 1)) : Int :=
  a (i.val + j.val)

/-- The Hankel transform `h_n = det(a_{i+j})_{0 ≤ i, j ≤ n}`. -/
def hankelTransform (a : Nat → Int) (n : Nat) : Int :=
  detInt (hankelMat a n)

/-- Even-first / odd-second permutation of `Fin (n + 1)` with `p = n / 2 + 1`. -/
def parityPerm (n : Nat) : Perm (n + 1) :=
  let p := n / 2 + 1
  let f : Fin (n + 1) → Fin (n + 1) := fun i =>
    if h : i.val < p then ⟨2 * i.val, by omega⟩
    else ⟨2 * (i.val - p) + 1, by omega⟩
  let g : Fin (n + 1) → Fin (n + 1) := fun j =>
    if h : j.val % 2 = 0 then ⟨j.val / 2, by omega⟩
    else ⟨p + j.val / 2, by omega⟩
  ⟨f, g,
   fun i => by
     dsimp only [f, g]
     by_cases h : i.val < p
     · simp only [h, ↓reduceDIte, show (2 * i.val) % 2 = 0 from by omega]
       exact Fin.ext (by dsimp only; omega)
     · simp only [h, ↓reduceDIte, show ¬ ((2 * (i.val - p) + 1) % 2 = 0) from by omega]
       exact Fin.ext (by dsimp only; omega),
   fun j => by
     dsimp only [f, g]
     by_cases h : j.val % 2 = 0
     · simp only [h, ↓reduceDIte, show j.val / 2 < p from by omega]
       exact Fin.ext (by dsimp only; omega)
     · simp only [h, ↓reduceDIte, show ¬ (p + j.val / 2 < p) from by omega]
       exact Fin.ext (by dsimp only; omega)⟩

/-- Block unit lower-triangular matrix `L = diag(1, L₀, 1, L₁)` for `n ≥ 1`. -/
def blockL (n : Nat) (i j : Fin (n + 1)) : Bool :=
  let p := n / 2 + 1
  if i.val = 0 then decide (j.val = 0)
  else if i.val < p then
    if 1 ≤ j.val ∧ j.val < p then L0 (i.val - 1) (j.val - 1) else false
  else if i.val = p then decide (j.val = p)
  else
    if p + 1 ≤ j.val then L1 (i.val - p - 1) (j.val - p - 1) else false

theorem blockL_diag (n : Nat) (i : Fin (n + 1)) : blockL n i i = true := by
  unfold blockL
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases hlt : i.val < n / 2 + 1
    · have h1 : 1 ≤ i.val ∧ i.val < n / 2 + 1 := by omega
      simp [h0, hlt, h1, L0_diag]
    · by_cases hp : i.val = n / 2 + 1
      · simp [hp]
      · have h2 : n / 2 + 1 + 1 ≤ i.val := by omega
        simp [h0, hlt, hp, h2, L1_diag]

theorem blockL_lower (n : Nat) (i j : Fin (n + 1)) (hij : i.val < j.val) : blockL n i j = false := by
  unfold blockL
  by_cases h0 : i.val = 0
  · have hne : j.val ≠ 0 := by omega
    simp [h0, hne]
  · by_cases hlt : i.val < n / 2 + 1
    · simp only [h0, hlt, ↓reduceIte]
      by_cases hj : 1 ≤ j.val ∧ j.val < n / 2 + 1
      · simp only [hj]
        exact L0_gt_zero (i.val - 1) (j.val - 1) (by omega)
      · simp [hj]
    · by_cases hp : i.val = n / 2 + 1
      · have hne : j.val ≠ n / 2 + 1 := by omega
        simp [hp, hne]
      · simp only [h0, hlt, hp, ↓reduceIte]
        have hj : n / 2 + 1 + 1 ≤ j.val := by omega
        simp only [hj, ↓reduceIte]
        exact L1_gt_zero (i.val - (n / 2 + 1) - 1) (j.val - (n / 2 + 1) - 1) (by omega)

/-- Arrowhead matrix `C_{p,q}`. -/
def matC (n : Nat) (i j : Fin (n + 1)) : Bool :=
  let p := n / 2 + 1
  if i.val = 0 then
    if j.val = 0 then true
    else if j.val < p then decide ((j.val - 1) % 2 = 0)
    else decide (j.val = p)
  else if i.val < p then
    if j.val = 0 then decide ((i.val - 1) % 2 = 0)
    else decide (i.val = j.val)
  else if i.val = p then
    if j.val = 0 then true
    else decide (p ≤ j.val)
  else
    decide (j.val = p ∨ i.val = j.val)

/-- Unit upper-triangular matrix `U` clearing `w` from row `0` and `v` from row `p`. -/
def matU (n : Nat) (i j : Fin (n + 1)) : Bool :=
  let p := n / 2 + 1
  if i.val = j.val then true
  else if i.val = 0 ∧ 1 ≤ j.val ∧ j.val < p then decide ((j.val - 1) % 2 = 0)
  else if i.val = p ∧ p + 1 ≤ j.val then true
  else false

theorem matU_diag (n : Nat) (i : Fin (n + 1)) : matU n i i = true := by
  unfold matU; simp

theorem matU_upper (n : Nat) (i j : Fin (n + 1)) (hji : j.val < i.val) : matU n i j = false := by
  unfold matU
  have hne : i.val ≠ j.val := by omega
  have h1 : ¬ (i.val = 0 ∧ 1 ≤ j.val ∧ j.val < n / 2 + 1) := by omega
  have h2 : ¬ (i.val = n / 2 + 1 ∧ n / 2 + 1 + 1 ≤ j.val) := by omega
  simp only [hne, h1, h2, ↓reduceIte]

/-- Parity of `1 + ∑_{j=0}^{p-2} [2 ∣ j]`. -/
def alphaBool (p : Nat) : Bool := decide (p % 4 = 0 ∨ p % 4 = 1)

/-- Parity of `1 + ∑_{j=0}^{q-2} 1`. -/
def betaBool (q : Nat) : Bool := decide (q % 2 = 1)

theorem xorNat_even_count (m : Nat) :
    xorNat m (fun k => decide (k % 2 = 0)) = decide (m % 4 = 1 ∨ m % 4 = 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorNat, ih]
    have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · have h1 : m % 2 = 0 := by omega
      have h2 : (m + 1) % 4 = 1 := by omega
      simp [h, h1, h2]
    · have h1 : m % 2 = 1 := by omega
      have h2 : (m + 1) % 4 = 2 := by omega
      simp [h, h1, h2]
    · have h1 : m % 2 = 0 := by omega
      have h2 : (m + 1) % 4 = 3 := by omega
      simp [h, h1, h2]
    · have h1 : m % 2 = 1 := by omega
      have h2 : (m + 1) % 4 = 0 := by omega
      simp [h, h1, h2]

theorem xorNat_ones (m : Nat) : xorNat m (fun _ => true) = decide (m % 2 = 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorNat, ih]
    have h2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases h2 with h | h
    · have h1 : (m + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (m + 1) % 2 = 0 := by omega
      simp [h, h1]

/-- Reduced diagonal + `{0, p}`-transposition matrix `D_{p,q}`. -/
def matD (n : Nat) (i j : Fin (n + 1)) : Bool :=
  let p := n / 2 + 1
  let q := (n + 1) / 2
  if i.val = 0 ∧ j.val = 0 then alphaBool p
  else if i.val = p ∧ j.val = p then betaBool q
  else if (i.val = 0 ∧ j.val = p) ∨ (i.val = p ∧ j.val = 0) then true
  else decide (i.val = j.val)

/-- Parameterized helpers (abstracting `p = n / 2 + 1`, `q = (n + 1) / 2`) for clean `simp`. -/
def parityPermP (n p : Nat) (hp : p = n / 2 + 1) : Perm (n + 1) :=
  let f : Fin (n + 1) → Fin (n + 1) := fun i =>
    if h : i.val < p then ⟨2 * i.val, by omega⟩
    else ⟨2 * (i.val - p) + 1, by omega⟩
  let g : Fin (n + 1) → Fin (n + 1) := fun j =>
    if h : j.val % 2 = 0 then ⟨j.val / 2, by omega⟩
    else ⟨p + j.val / 2, by omega⟩
  ⟨f, g,
   fun i => by
     dsimp only [f, g]
     by_cases h : i.val < p
     · simp only [h, ↓reduceDIte, show (2 * i.val) % 2 = 0 from by omega]
       exact Fin.ext (by dsimp only; omega)
     · simp only [h, ↓reduceDIte, show ¬ ((2 * (i.val - p) + 1) % 2 = 0) from by omega]
       exact Fin.ext (by dsimp only; omega),
   fun j => by
     dsimp only [f, g]
     by_cases h : j.val % 2 = 0
     · simp only [h, ↓reduceDIte, show j.val / 2 < p from by omega]
       exact Fin.ext (by dsimp only; omega)
     · simp only [h, ↓reduceDIte, show ¬ (p + j.val / 2 < p) from by omega]
       exact Fin.ext (by dsimp only; omega)⟩

def blockLP (p n : Nat) (i j : Fin (n + 1)) : Bool :=
  if i.val = 0 then decide (j.val = 0)
  else if i.val < p then
    if 1 ≤ j.val ∧ j.val < p then L0 (i.val - 1) (j.val - 1) else false
  else if i.val = p then decide (j.val = p)
  else
    if p + 1 ≤ j.val then L1 (i.val - p - 1) (j.val - p - 1) else false

def matCP (p n : Nat) (i j : Fin (n + 1)) : Bool :=
  if i.val = 0 then
    if j.val = 0 then true
    else if j.val < p then decide ((j.val - 1) % 2 = 0)
    else decide (j.val = p)
  else if i.val < p then
    if j.val = 0 then decide ((i.val - 1) % 2 = 0)
    else decide (i.val = j.val)
  else if i.val = p then
    if j.val = 0 then true
    else decide (p ≤ j.val)
  else
    decide (j.val = p ∨ i.val = j.val)

def matUP (p n : Nat) (i j : Fin (n + 1)) : Bool :=
  if i.val = j.val then true
  else if i.val = 0 ∧ 1 ≤ j.val ∧ j.val < p then decide ((j.val - 1) % 2 = 0)
  else if i.val = p ∧ p + 1 ≤ j.val then true
  else false

def matDP (p q n : Nat) (i j : Fin (n + 1)) : Bool :=
  if i.val = 0 ∧ j.val = 0 then alphaBool p
  else if i.val = p ∧ j.val = p then betaBool q
  else if (i.val = 0 ∧ j.val = p) ∨ (i.val = p ∧ j.val = 0) then true
  else decide (i.val = j.val)

theorem parityPerm_eq_P (n p : Nat) (hp : p = n / 2 + 1) :
    parityPerm n = parityPermP n p hp := by subst hp; rfl

theorem blockL_eq_P (n p : Nat) (hp : p = n / 2 + 1) :
    blockL n = blockLP p n := by subst hp; rfl

theorem matC_eq_P (n p : Nat) (hp : p = n / 2 + 1) :
    matC n = matCP p n := by subst hp; rfl

theorem matU_eq_P (n p : Nat) (hp : p = n / 2 + 1) :
    matU n = matUP p n := by subst hp; rfl

theorem matD_eq_P (n p q : Nat) (hp : p = n / 2 + 1) (hq : q = (n + 1) / 2) :
    matD n = matDP p q n := by subst hp; subst hq; rfl

/-- Step 3A: Exact `(blockL n * matC n * (blockL n)^T) = P H_n P^T` over `F₂` for `n ≥ 1`. -/
theorem step3_LCLT (n : Nat) (hn : 1 ≤ n) :
    matMulBool (matMulBool (blockL n) (matC n)) (fun i j => blockL n j i) =
    (fun i j => oddInt (hankelMat barrySeq n ((parityPerm n).toFun i) ((parityPerm n).toFun j))) := by
  have ⟨p, hp_def⟩ : ∃ p, p = n / 2 + 1 := ⟨n / 2 + 1, rfl⟩
  rw [blockL_eq_P n p hp_def, matC_eq_P n p hp_def, parityPerm_eq_P n p hp_def]
  have hp_lt : p < n + 1 := by omega
  -- First compute `LC := matMulBool (blockLP p n) (matCP p n)` cleanly in 4 row cases!
  have hLC : ∀ i k : Fin (n + 1), matMulBool (blockLP p n) (matCP p n) i k =
      if i.val = 0 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ k
      else if i.val < p then
        if k.val = 0 then bSeq i.val
        else if 1 ≤ k.val ∧ k.val < p then L0 (i.val - 1) (k.val - 1)
        else false
      else if i.val = p then matCP p n ⟨p, hp_lt⟩ k
      else
        if k.val = p then R (i.val - p - 1)
        else if p + 1 ≤ k.val then L1 (i.val - p - 1) (k.val - p - 1)
        else false := by
    intro i k
    unfold matMulBool
    by_cases hi0 : i.val = 0
    · rw [xorNat_single (k := 0) (Nat.zero_lt_succ n)]
      · simp only [Nat.zero_lt_succ, ↓reduceDIte, hi0, blockLP, ↓reduceIte, decide_true, Bool.true_and]
      · intro r hr hne
        simp only [hr, ↓reduceDIte, hi0, blockLP, ↓reduceIte, hne, decide_false, Bool.false_and]
    · by_cases hilt : i.val < p
      · simp only [hi0, hilt, ↓reduceIte]
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte]
          -- Sum over r ∈ [1, p-1] of L0 (i-1) (r-1) && [(r-1)%2 = 0]
          have hsub : xorNat (n + 1) (fun r => if h : r < n + 1 then blockLP p n i ⟨r, h⟩ && matCP p n ⟨r, h⟩ k else false) =
              xorNat (p - 1) (fun t => L0 (i.val - 1) t && decide (t % 2 = 0)) := by
            have hsp : n + 1 = 1 + ((p - 1) + (n + 1 - p)) := by omega
            rw [xorNat_split hsp, xorNat_add]
            have hz0 : xorNat 1 (fun r => if h : r < n + 1 then blockLP p n i ⟨r, h⟩ && matCP p n ⟨r, h⟩ k else false) = false := by
              simp [xorNat, blockLP, hi0, hilt]
            have hz2 : xorNat (n + 1 - p) (fun t =>
                if h : 1 + ((p - 1) + t) < n + 1 then blockLP p n i ⟨1 + ((p - 1) + t), h⟩ && matCP p n ⟨1 + ((p - 1) + t), h⟩ k else false) = false :=
              xorNat_false _ _ (fun t ht => by
                have hlt : 1 + ((p - 1) + t) < n + 1 := by omega
                have hge : ¬ (1 + ((p - 1) + t) < p) := by omega
                simp [hlt, blockLP, hi0, hilt, hge])
            rw [hz0, hz2, xor_false_l, xor_false_r]
            apply xorNat_congr
            intro t ht
            have hlt : 1 + t < n + 1 := by omega
            have h1 : 1 ≤ 1 + t ∧ 1 + t < p := by omega
            have hne0 : 1 + t ≠ 0 := by omega
            have htp : 1 + t < p := by omega
            simp [hlt, blockLP, matCP, hi0, hilt, h1, hk0]
          rw [hsub, L0_dot_w (i.val - 1) (p - 1) (by omega)]
          congr 1; omega
        · by_cases hkp : 1 ≤ k.val ∧ k.val < p
          · simp only [hk0, hkp, ↓reduceIte]
            rw [xorNat_single (k := k.val) k.isLt]
            · simp only [k.isLt, ↓reduceDIte, blockLP, matCP, hi0, hilt, hkp, hk0, ↓reduceIte,
                decide_true, Bool.and_true]
            · intro r hr hne
              simp only [hr, ↓reduceDIte, blockLP, matCP, hi0, hilt]
              by_cases hrp : 1 ≤ r ∧ r < p
              · have hr0 : r ≠ 0 := by omega
                simp [hrp, hr0, hk0, hne]
              · simp [hrp]
          · simp only [hk0, hkp, ↓reduceIte]
            apply xorNat_false
            intro r hr
            simp only [hr, ↓reduceDIte, blockLP, hi0, hilt]
            by_cases hrp : 1 ≤ r ∧ r < p
            · have hr0 : r ≠ 0 := by omega
              have hne : r ≠ k.val := by omega
              simp [hrp, matCP, hr0, hk0, hne]
            · simp [hrp]
      · by_cases hip : i.val = p
        · simp only [hip, show p ≠ 0 from by omega, Nat.lt_irrefl p, ↓reduceIte]
          rw [xorNat_single (k := p) hp_lt]
          · simp only [hp_lt, ↓reduceDIte, blockLP, hip, show p ≠ 0 from by omega,
              Nat.lt_irrefl p, ↓reduceIte, decide_true, Bool.true_and]
          · intro r hr hne
            simp only [hr, ↓reduceDIte, blockLP, hip, show p ≠ 0 from by omega,
              Nat.lt_irrefl p, ↓reduceIte, hne, decide_false, Bool.false_and]
        · simp only [hi0, hilt, hip, ↓reduceIte]
          by_cases hkp : k.val = p
          · simp only [hkp, ↓reduceIte]
            have hsub : xorNat (n + 1) (fun r => if h : r < n + 1 then blockLP p n i ⟨r, h⟩ && matCP p n ⟨r, h⟩ k else false) =
                xorNat (n - p) (fun t => L1 (i.val - p - 1) t) := by
              have hsp : n + 1 = (p + 1) + (n - p) := by omega
              rw [xorNat_split hsp]
              have hz0 : xorNat (p + 1) (fun r => if h : r < n + 1 then blockLP p n i ⟨r, h⟩ && matCP p n ⟨r, h⟩ k else false) = false :=
                xorNat_false _ _ (fun r hr => by
                  have hlt : r < n + 1 := by omega
                  have hle : ¬ (p + 1 ≤ r) := by omega
                  simp [hlt, blockLP, hi0, hilt, hip, hle])
              rw [hz0, xor_false_l]
              apply xorNat_congr
              intro t ht
              have hlt : p + 1 + t < n + 1 := by omega
              have hge : p + 1 ≤ p + 1 + t := by omega
              have hne0 : p + 1 + t ≠ 0 := by omega
              have hnlt : ¬ (p + 1 + t < p) := by omega
              have hnep : p + 1 + t ≠ p := by omega
              have hsub2 : p + 1 + t - p - 1 = t := by omega
              simp [hlt, blockLP, matCP, hi0, hilt, hip, hge, hnlt, hnep, hkp, hsub2]
            rw [hsub, L1_dot_v (i.val - p - 1) (n - p) (by omega)]
          · by_cases hkg : p + 1 ≤ k.val
            · simp only [hkp, hkg, ↓reduceIte]
              rw [xorNat_single (k := k.val) k.isLt]
              · simp only [k.isLt, ↓reduceDIte, blockLP, matCP, hi0, hilt, hip, hkg,
                  show k.val ≠ 0 from by omega, show ¬ (k.val < p) from by omega, hkp,
                  ↓reduceIte, or_true, decide_true, Bool.and_true]
              · intro r hr hne
                simp only [hr, ↓reduceDIte, blockLP, hi0, hilt, hip]
                by_cases hrg : p + 1 ≤ r
                · simp [hrg, matCP, show r ≠ 0 from by omega, show ¬ (r < p) from by omega,
                    show r ≠ p from by omega, hkp, hne]
                · simp [hrg]
            · simp only [hkp, hkg, ↓reduceIte]
              apply xorNat_false
              intro r hr
              simp only [hr, ↓reduceDIte, blockLP, hi0, hilt, hip]
              by_cases hrg : p + 1 ≤ r
              · have hne : r ≠ k.val := by omega
                simp [hrg, matCP, show r ≠ 0 from by omega, show ¬ (r < p) from by omega,
                  show r ≠ p from by omega, hkp, hne]
              · simp [hrg]
  -- Now evaluate `(LC * L^T)_{i, j}` in 4×4 block cases and match `oddInt (barrySeq (perm i + perm j))`!
  funext i j
  change xorNat (n + 1) (fun k => if h : k < n + 1 then matMulBool (blockLP p n) (matCP p n) i ⟨k, h⟩ && blockLP p n j ⟨k, h⟩ else false) = _
  -- Rewrite `LC` using `hLC`
  have hLCre : xorNat (n + 1) (fun k => if h : k < n + 1 then matMulBool (blockLP p n) (matCP p n) i ⟨k, h⟩ && blockLP p n j ⟨k, h⟩ else false) =
      xorNat (n + 1) (fun k => if h : k < n + 1 then
        (if i.val = 0 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ ⟨k, h⟩
         else if i.val < p then
           if k = 0 then bSeq i.val else if 1 ≤ k ∧ k < p then L0 (i.val - 1) (k - 1) else false
         else if i.val = p then matCP p n ⟨p, hp_lt⟩ ⟨k, h⟩
         else
           if k = p then R (i.val - p - 1) else if p + 1 ≤ k then L1 (i.val - p - 1) (k - p - 1) else false)
        && blockLP p n j ⟨k, h⟩ else false) :=
    xorNat_congr (fun k hk => by simp only [hk, ↓reduceDIte, hLC i ⟨k, hk⟩])
  rw [hLCre]
  -- Evaluate RHS `oddInt (hankelMat ...)` directly per block!
  unfold hankelMat parityPermP
  dsimp only
  by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
  · -- (0, 0)
    rw [xorNat_single (k := 0) (Nat.zero_lt_succ n)]
    · simp [hi0, hj0, blockLP, matCP, show (0 : Nat) < p from by omega, barrySeq, oddInt]
    · intro k hk hne; simp [hk, hj0, blockLP, hne]
  · -- (0, j>0)
    by_cases hjlt : j.val < p
    · have hsub : xorNat (n + 1) (fun k => if h : k < n + 1 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ ⟨k, h⟩ && blockLP p n j ⟨k, h⟩ else false) =
          xorNat (p - 1) (fun t => L0 (j.val - 1) t && decide (t % 2 = 0)) := by
        have hsp : n + 1 = 1 + ((p - 1) + (n + 1 - p)) := by omega
        rw [xorNat_split hsp, xorNat_add]
        have hz0 : xorNat 1 (fun k => if h : k < n + 1 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ ⟨k, h⟩ && blockLP p n j ⟨k, h⟩ else false) = false := by
          simp [xorNat, blockLP, hj0, hjlt]
        have hz2 : xorNat (n + 1 - p) (fun t => if h : 1 + ((p - 1) + t) < n + 1 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ ⟨1 + ((p - 1) + t), h⟩ && blockLP p n j ⟨1 + ((p - 1) + t), h⟩ else false) = false :=
          xorNat_false _ _ (fun t ht => by
            have hlt : 1 + ((p - 1) + t) < n + 1 := by omega
            simp [hlt, blockLP, hj0, hjlt, show ¬ (1 + ((p - 1) + t) < p) from by omega])
        rw [hz0, hz2, xor_false_l, xor_false_r]
        apply xorNat_congr
        intro t ht
        have hlt : 1 + t < n + 1 := by omega
        simp [hlt, blockLP, matCP, hj0, hjlt, show 1 ≤ 1 + t ∧ 1 + t < p from by omega,
          Bool.and_comm]
      have hcon : xorNat (n + 1) (fun k => if h : k < n + 1 then
          (if i.val = 0 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ ⟨k, h⟩
           else if i.val < p then if k = 0 then bSeq i.val else if 1 ≤ k ∧ k < p then L0 (i.val - 1) (k - 1) else false
           else if i.val = p then matCP p n ⟨p, hp_lt⟩ ⟨k, h⟩
           else if k = p then R (i.val - p - 1) else if p + 1 ≤ k then L1 (i.val - p - 1) (k - p - 1) else false)
          && blockLP p n j ⟨k, h⟩ else false) =
          xorNat (n + 1) (fun k => if h : k < n + 1 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ ⟨k, h⟩ && blockLP p n j ⟨k, h⟩ else false) :=
        xorNat_congr (fun k hk => by simp [hk, hi0])
      rw [hcon, hsub, L0_dot_w (j.val - 1) (p - 1) (by omega)]
      simp only [hi0, show (0 : Nat) < p from by omega, hjlt, ↓reduceDIte, Nat.mul_zero, Nat.zero_add]
      rw [oddInt_barrySeq_even]
      congr 1; omega
    · by_cases hjp : j.val = p
      · rw [xorNat_single (k := p) hp_lt]
        · simp [hi0, hjp, hp_lt, blockLP, matCP, show (0 : Nat) < p from by omega,
            show p ≠ 0 from by omega, show ¬ (p < p) from Nat.lt_irrefl p, barrySeq, oddInt]
        · intro k hk hne; simp [hk, hjp, show p ≠ 0 from by omega, blockLP, hne]
      · have hz : xorNat (n + 1) (fun k => if h : k < n + 1 then
            (if i.val = 0 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ ⟨k, h⟩
             else if i.val < p then if k = 0 then bSeq i.val else if 1 ≤ k ∧ k < p then L0 (i.val - 1) (k - 1) else false
             else if i.val = p then matCP p n ⟨p, hp_lt⟩ ⟨k, h⟩
             else if k = p then R (i.val - p - 1) else if p + 1 ≤ k then L1 (i.val - p - 1) (k - p - 1) else false)
            && blockLP p n j ⟨k, h⟩ else false) = false :=
          xorNat_false _ _ (fun k hk => by
            simp only [hk, ↓reduceDIte, hi0, ↓reduceIte, blockLP, hj0, hjlt, hjp]
            by_cases hkg : p + 1 ≤ k
            · simp [hkg, matCP, show k ≠ 0 from by omega, show ¬ (k < p) from by omega, show k ≠ p from by omega]
            · simp [hkg])
        rw [hz]
        simp only [hi0, show (0 : Nat) < p from by omega, hjlt, ↓reduceDIte, Nat.mul_zero, Nat.zero_add]
        rw [oddInt_barrySeq_odd]
        have hne : j.val - p ≠ 0 := by omega
        simp [hne]
  · -- (i>0, 0)
    rw [xorNat_single (k := 0) (Nat.zero_lt_succ n)]
    · by_cases hilt : i.val < p
      · simp only [Nat.zero_lt_succ, ↓reduceDIte, hi0, hilt, ↓reduceIte, hj0, blockLP, decide_true, Bool.and_true,
          show (0 : Nat) < p from by omega, Nat.mul_zero, Nat.add_zero]
        rw [oddInt_barrySeq_even]
      · by_cases hip : i.val = p
        · simp [hip, hj0, blockLP, matCP, show (0 : Nat) < p from by omega, barrySeq, oddInt]
        · simp only [Nat.zero_lt_succ, ↓reduceDIte, hi0, hilt, hip, ↓reduceIte,
            show (0 : Nat) ≠ p from by omega, show ¬ (p + 1 ≤ 0) from by omega, Bool.false_and,
            hj0, show (0 : Nat) < p from by omega, Nat.mul_zero, Nat.add_zero]
          rw [oddInt_barrySeq_odd]
          have hne : i.val - p ≠ 0 := by omega
          simp [hne]
    · intro k hk hne; simp [hk, hj0, blockLP, hne]
  · -- (i>0, j>0)
    by_cases hilt : i.val < p <;> by_cases hjlt : j.val < p
    · -- (1..p-1, 1..p-1): L0 Gram!
      have hsub : xorNat (n + 1) (fun k => if h : k < n + 1 then
          (if i.val = 0 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ ⟨k, h⟩
           else if i.val < p then if k = 0 then bSeq i.val else if 1 ≤ k ∧ k < p then L0 (i.val - 1) (k - 1) else false
           else if i.val = p then matCP p n ⟨p, hp_lt⟩ ⟨k, h⟩
           else if k = p then R (i.val - p - 1) else if p + 1 ≤ k then L1 (i.val - p - 1) (k - p - 1) else false)
          && blockLP p n j ⟨k, h⟩ else false) =
          xorNat (p - 1) (fun t => L0 (i.val - 1) t && L0 (j.val - 1) t) := by
        have hsp : n + 1 = 1 + ((p - 1) + (n + 1 - p)) := by omega
        rw [xorNat_split hsp, xorNat_add]
        have hz0 : ∀ f : (k : Nat) → k < n + 1 → Bool, xorNat 1 (fun k => if h : k < n + 1 then f k h && blockLP p n j ⟨k, h⟩ else false) = false := by
          intro f; simp [xorNat, blockLP, hj0, hjlt]
        have hz2 : ∀ f : (t : Nat) → 1 + (p - 1 + t) < n + 1 → Bool, xorNat (n + 1 - p) (fun t => if h : 1 + (p - 1 + t) < n + 1 then f t h && blockLP p n j ⟨1 + (p - 1 + t), h⟩ else false) = false :=
          fun f => xorNat_false _ _ (fun t ht => by
            have hlt : 1 + (p - 1 + t) < n + 1 := by omega
            simp [hlt, blockLP, hj0, hjlt, show ¬ (1 + (p - 1 + t) < p) from by omega])
        rw [hz0, hz2, xor_false_l, xor_false_r]
        apply xorNat_congr
        intro t ht
        have hlt : 1 + t < n + 1 := by omega
        simp [hlt, hi0, hilt, hj0, hjlt, blockLP,
          show 1 ≤ 1 + t ∧ 1 + t < p from by omega]
      rw [hsub, L0_gram (i.val - 1) (j.val - 1) (p - 1) (by omega)]
      simp only [hilt, hjlt, ↓reduceDIte]
      have hsum : 2 * i.val + 2 * j.val = 2 * (i.val + j.val) := by omega
      rw [hsum, oddInt_barrySeq_even]
      have hge2 : i.val + j.val = (i.val - 1 + (j.val - 1)) + 2 := by omega
      rw [hge2]; rfl
    · -- (1..p-1, p..n): always 0!
      have hz : xorNat (n + 1) (fun k => if h : k < n + 1 then
          (if i.val = 0 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ ⟨k, h⟩
           else if i.val < p then if k = 0 then bSeq i.val else if 1 ≤ k ∧ k < p then L0 (i.val - 1) (k - 1) else false
           else if i.val = p then matCP p n ⟨p, hp_lt⟩ ⟨k, h⟩
           else if k = p then R (i.val - p - 1) else if p + 1 ≤ k then L1 (i.val - p - 1) (k - p - 1) else false)
          && blockLP p n j ⟨k, h⟩ else false) = false :=
        xorNat_false _ _ (fun k hk => by
          simp only [hk, ↓reduceDIte, hi0, hilt, ↓reduceIte, blockLP, hj0, hjlt]
          by_cases hjp : j.val = p
          · by_cases hk0 : k = 0
            · simp [hjp, hk0, show (0 : Nat) ≠ p from by omega]
            · by_cases hkp : 1 ≤ k ∧ k < p
              · simp [hjp, hk0, hkp, show k ≠ p from by omega]
              · simp [hjp, hk0, hkp]
          · by_cases hk0 : k = 0
            · simp [hjp, hk0, show ¬ (p + 1 ≤ 0) from by omega]
            · by_cases hkp : 1 ≤ k ∧ k < p
              · simp [hjp, hk0, hkp, show ¬ (p + 1 ≤ k) from by omega]
              · simp [hjp, hk0, hkp])
      rw [hz]
      simp only [hilt, hjlt, ↓reduceDIte]
      have hsum : 2 * i.val + (2 * (j.val - p) + 1) = 2 * (i.val + (j.val - p)) + 1 := by omega
      rw [hsum, oddInt_barrySeq_odd]
      have hne : i.val + (j.val - p) ≠ 0 := by omega
      simp only [hne, decide_false]
    · -- (p..n, 1..p-1): always 0!
      have hz : xorNat (n + 1) (fun k => if h : k < n + 1 then
          (if i.val = 0 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ ⟨k, h⟩
           else if i.val < p then if k = 0 then bSeq i.val else if 1 ≤ k ∧ k < p then L0 (i.val - 1) (k - 1) else false
           else if i.val = p then matCP p n ⟨p, hp_lt⟩ ⟨k, h⟩
           else if k = p then R (i.val - p - 1) else if p + 1 ≤ k then L1 (i.val - p - 1) (k - p - 1) else false)
          && blockLP p n j ⟨k, h⟩ else false) = false :=
        xorNat_false _ _ (fun k hk => by
          simp only [hk, ↓reduceDIte, hi0, hilt, ↓reduceIte, blockLP, hj0, hjlt]
          by_cases hkp : 1 ≤ k ∧ k < p
          · by_cases hip : i.val = p
            · simp [hkp, hip, matCP, show p ≠ 0 from by omega, show ¬ (p < p) from Nat.lt_irrefl p,
                show k ≠ 0 from by omega, show ¬ (p ≤ k) from by omega]
            · simp [hkp, hip, show k ≠ p from by omega, show ¬ (p + 1 ≤ k) from by omega]
          · simp [hkp])
      rw [hz]
      simp only [hilt, hjlt, ↓reduceDIte]
      have hsum : (2 * (i.val - p) + 1) + 2 * j.val = 2 * ((i.val - p) + j.val) + 1 := by omega
      rw [hsum, oddInt_barrySeq_odd]
      have hne : (i.val - p) + j.val ≠ 0 := by omega
      simp only [hne, decide_false]
    · -- (p..n, p..n): 4 subcases (p,p), (p, >p), (>p, p), (>p, >p)
      by_cases hip : i.val = p <;> by_cases hjp : j.val = p
      · -- (p, p)
        rw [xorNat_single (k := p) hp_lt]
        · simp only [hp_lt, ↓reduceDIte, hip, hjp, ↓reduceIte,
            blockLP, matCP, show p ≠ 0 from by omega, Nat.lt_irrefl p, Nat.le_refl p,
            decide_true, Bool.and_true, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
          rw [show (1 : Nat) + 1 = 2 * 1 from rfl, oddInt_barrySeq_even]; rfl
        · intro k hk hne; simp [hk, hjp, show p ≠ 0 from by omega, blockLP, hne]
      · -- (p, >p): L1_dot_v
        have hsub : xorNat (n + 1) (fun k => if h : k < n + 1 then
            (if i.val = 0 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ ⟨k, h⟩
             else if i.val < p then if k = 0 then bSeq i.val else if 1 ≤ k ∧ k < p then L0 (i.val - 1) (k - 1) else false
             else if i.val = p then matCP p n ⟨p, hp_lt⟩ ⟨k, h⟩
             else if k = p then R (i.val - p - 1) else if p + 1 ≤ k then L1 (i.val - p - 1) (k - p - 1) else false)
            && blockLP p n j ⟨k, h⟩ else false) =
            xorNat (n - p) (fun t => L1 (j.val - p - 1) t) := by
          have hsp : n + 1 = (p + 1) + (n - p) := by omega
          rw [xorNat_split hsp]
          have hz0 : ∀ f : (k : Nat) → k < n + 1 → Bool, xorNat (p + 1) (fun k => if h : k < n + 1 then f k h && blockLP p n j ⟨k, h⟩ else false) = false :=
            fun f => xorNat_false _ _ (fun k hk => by
              have hlt : k < n + 1 := by omega
              simp [hlt, blockLP, hj0, hjlt, hjp, show ¬ (p + 1 ≤ k) from by omega])
          rw [hz0, xor_false_l]
          apply xorNat_congr
          intro t ht
          have hlt : p + 1 + t < n + 1 := by omega
          have hsub2 : p + 1 + t - p - 1 = t := by omega
          simp [hlt, hip, hj0, hjlt, hjp, blockLP, matCP,
            show p ≠ 0 from by omega, show ¬ (p < p) from Nat.lt_irrefl p,
            show p ≤ p + 1 + t from by omega,
            show p + 1 ≤ p + 1 + t from by omega, hsub2]
        rw [hsub, L1_dot_v (j.val - p - 1) (n - p) (by omega)]
        simp only [hjlt, ↓reduceDIte, hip, Nat.lt_irrefl p, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
        have hsum : 1 + (2 * (j.val - p) + 1) = 2 * (j.val - p + 1) := by omega
        rw [hsum, oddInt_barrySeq_even]
        have hge2 : j.val - p + 1 = (j.val - p - 1) + 2 := by omega
        rw [hge2]; rfl
      · -- (>p, p)
        rw [xorNat_single (k := p) hp_lt]
        · simp only [hp_lt, ↓reduceDIte, hi0, hilt, hip, ↓reduceIte, hjp, blockLP,
            show p ≠ 0 from by omega, Nat.lt_irrefl p, decide_true, Bool.and_true, Nat.sub_self,
            Nat.mul_zero, Nat.zero_add]
          have hsum : 2 * (i.val - p) + 1 + 1 = 2 * (i.val - p + 1) := by omega
          rw [hsum, oddInt_barrySeq_even]
          have hge2 : i.val - p + 1 = (i.val - p - 1) + 2 := by omega
          rw [hge2]; rfl
        · intro k hk hne; simp [hk, hjp, show p ≠ 0 from by omega, blockLP, hne]
      · -- (>p, >p): L1 Gram!
        have hsub : xorNat (n + 1) (fun k => if h : k < n + 1 then
            (if i.val = 0 then matCP p n ⟨0, Nat.zero_lt_succ n⟩ ⟨k, h⟩
             else if i.val < p then if k = 0 then bSeq i.val else if 1 ≤ k ∧ k < p then L0 (i.val - 1) (k - 1) else false
             else if i.val = p then matCP p n ⟨p, hp_lt⟩ ⟨k, h⟩
             else if k = p then R (i.val - p - 1) else if p + 1 ≤ k then L1 (i.val - p - 1) (k - p - 1) else false)
            && blockLP p n j ⟨k, h⟩ else false) =
            xorNat (n - p) (fun t => L1 (i.val - p - 1) t && L1 (j.val - p - 1) t) := by
          have hsp : n + 1 = (p + 1) + (n - p) := by omega
          rw [xorNat_split hsp]
          have hz0 : ∀ f : (k : Nat) → k < n + 1 → Bool, xorNat (p + 1) (fun k => if h : k < n + 1 then f k h && blockLP p n j ⟨k, h⟩ else false) = false :=
            fun f => xorNat_false _ _ (fun k hk => by
              have hlt : k < n + 1 := by omega
              simp [hlt, blockLP, hj0, hjlt, hjp, show ¬ (p + 1 ≤ k) from by omega])
          rw [hz0, xor_false_l]
          apply xorNat_congr
          intro t ht
          have hlt : p + 1 + t < n + 1 := by omega
          have hsub2 : p + 1 + t - p - 1 = t := by omega
          simp [hlt, hi0, hilt, hip, hj0, hjlt, hjp, blockLP,
            show p + 1 + t ≠ p from by omega, show p + 1 ≤ p + 1 + t from by omega, hsub2]
        rw [hsub, L1_gram (i.val - p - 1) (j.val - p - 1) (n - p) (by omega)]
        simp only [hilt, hjlt, ↓reduceDIte]
        have hsum : (2 * (i.val - p) + 1) + (2 * (j.val - p) + 1) = 2 * ((i.val - p) + (j.val - p) + 1) := by omega
        rw [hsum, oddInt_barrySeq_even]
        have hge2 : (i.val - p) + (j.val - p) + 1 = (i.val - p - 1 + (j.val - p - 1) + 1) + 2 := by omega
        rw [hge2]; rfl

/-- Step 4: Exact `U * C * U^T = D_{p,q}` over `F₂` for `n ≥ 1`. -/
theorem step4_UCUT (n : Nat) (hn : 1 ≤ n) :
    matMulBool (matMulBool (matU n) (matC n)) (fun i j => matU n j i) = matD n := by
  have ⟨p, hp_def⟩ : ∃ p, p = n / 2 + 1 := ⟨n / 2 + 1, rfl⟩
  have ⟨q, hq_def⟩ : ∃ q, q = (n + 1) / 2 := ⟨(n + 1) / 2, rfl⟩
  rw [matU_eq_P n p hp_def, matC_eq_P n p hp_def, matD_eq_P n p q hp_def hq_def]
  have hp_lt : p < n + 1 := by omega
  have hq_eq : n - p = q - 1 := by omega
  -- First compute `UC := matMulBool (matUP p n) (matCP p n)` cleanly!
  have hUC : ∀ i k : Fin (n + 1), matMulBool (matUP p n) (matCP p n) i k =
      if i.val = 0 then
        if k.val = 0 then alphaBool p
        else decide (k.val = p)
      else if i.val = p then
        if k.val = 0 then true
        else if k.val = p then betaBool q
        else false
      else matCP p n i k := by
    intro i k
    unfold matMulBool
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte]
        have hsp : n + 1 = 1 + ((p - 1) + (n + 1 - p)) := by omega
        rw [xorNat_split hsp, xorNat_add]
        have h0 : xorNat 1 (fun r => if h : r < n + 1 then matUP p n i ⟨r, h⟩ && matCP p n ⟨r, h⟩ k else false) = true := by
          simp [xorNat, hi0, hk0, matUP, matCP]
        have hz2 : xorNat (n + 1 - p) (fun t => if h : 1 + ((p - 1) + t) < n + 1 then
            matUP p n i ⟨1 + ((p - 1) + t), h⟩ && matCP p n ⟨1 + ((p - 1) + t), h⟩ k else false) = false :=
          xorNat_false _ _ (fun t ht => by
            have hlt : 1 + ((p - 1) + t) < n + 1 := by omega
            simp [hlt, matUP, hi0, show 0 ≠ 1 + ((p - 1) + t) from by omega,
              show ¬ (1 + ((p - 1) + t) < p) from by omega, show (0 : Nat) ≠ p from by omega])
        rw [h0, hz2, xor_false_r]
        have hmid : xorNat (p - 1) (fun t => if h : 1 + t < n + 1 then
            matUP p n i ⟨1 + t, h⟩ && matCP p n ⟨1 + t, h⟩ k else false) =
            xorNat (p - 1) (fun t => decide (t % 2 = 0)) :=
          xorNat_congr (fun t ht => by
            have hlt : 1 + t < n + 1 := by omega
            simp [hlt, matUP, matCP, hi0, hk0, show 0 ≠ 1 + t from by omega,
              show 1 ≤ 1 + t ∧ 1 + t < p from by omega])
        rw [hmid, xorNat_even_count]
        unfold alphaBool
        have h4 : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
        rcases h4 with h | h | h | h
        · have : (p - 1) % 4 = 3 := by omega
          simp [h, this]
        · have : (p - 1) % 4 = 0 := by omega
          simp [h, this]
        · have : (p - 1) % 4 = 1 := by omega
          simp [h, this]
        · have : (p - 1) % 4 = 2 := by omega
          simp [h, this]
      · by_cases hklt : k.val < p
        · simp only [hk0, show k.val ≠ p from by omega, decide_false, ↓reduceIte]
          -- Only r = 0 and r = k.val contribute, and both equal `decide ((k.val - 1) % 2 = 0)`!
          have hsp : n + 1 = 1 + n := by omega
          rw [xorNat_succ_shift]
          have htail : xorNat n (fun t => if h : t + 1 < n + 1 then matUP p n i ⟨t + 1, h⟩ && matCP p n ⟨t + 1, h⟩ k else false) =
              decide ((k.val - 1) % 2 = 0) := by
            rw [xorNat_single (k := k.val - 1) (by omega)]
            · have hk1 : k.val - 1 + 1 = k.val := by omega
              simp [hk1, k.isLt, matUP, matCP, hi0, hk0, hklt,
                show 0 ≠ k.val from by omega, show 1 ≤ k.val from by omega]
            · intro t ht hne
              have hlt : t + 1 < n + 1 := by omega
              by_cases htlt : t + 1 < p
              · simp [hlt, matUP, matCP, hi0, hk0, htlt,
                  show t + 1 ≠ k.val from by omega]
              · simp [hlt, matUP, hi0, htlt, show (0 : Nat) ≠ p from by omega]
          rw [htail]
          simp [matUP, matCP, hi0, hk0, hklt]
        · by_cases hkp : k.val = p
          · simp only [hkp, decide_true]
            rw [xorNat_single (k := 0) (Nat.zero_lt_succ n)]
            · simp [hi0, hkp, matUP, matCP, show p ≠ 0 from by omega, show ¬ (p < p) from Nat.lt_irrefl p]
            · intro r hr hne
              by_cases hrlt : r < p
              · simp [hr, matUP, matCP, hi0, hkp, hne, hrlt, show r ≠ p from by omega, show p ≠ 0 from by omega]
              · simp [hr, matUP, hi0, hne.symm, hrlt, show (0 : Nat) ≠ p from by omega]
          · simp only [hk0, hkp, decide_false, ↓reduceIte]
            apply xorNat_false
            intro r hr
            by_cases hr0 : r = 0
            · simp [hr0, matUP, matCP, hi0, hk0, hklt, hkp]
            · by_cases hrlt : r < p
              · simp [hr, matUP, matCP, hi0, hk0, hr0, hrlt, show r ≠ k.val from by omega]
              · simp [hr, matUP, hi0, show 0 ≠ r from by omega, hrlt, show (0 : Nat) ≠ p from by omega]
    · by_cases hip : i.val = p
      · simp only [hip, show p ≠ 0 from by omega, ↓reduceIte]
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte]
          rw [xorNat_single (k := p) hp_lt]
          · simp [hip, hk0, hp_lt, matUP, matCP, show p ≠ 0 from by omega, show ¬ (p < p) from Nat.lt_irrefl p]
          · intro r hr hne
            by_cases hrg : p + 1 ≤ r
            · simp [hr, matUP, matCP, hip, hk0, hrg, show r ≠ 0 from by omega,
                show ¬ (r < p) from by omega, show r ≠ p from by omega, show (0 : Nat) ≠ p from by omega]
            · simp [hr, matUP, hip, hne.symm, hrg, show p ≠ 0 from by omega]
        · by_cases hkp : k.val = p
          · simp only [hkp, ↓reduceIte]
            have hsp : n + 1 = p + (1 + (n - p)) := by omega
            rw [xorNat_split hsp, xorNat_add]
            have hz0 : xorNat p (fun r => if h : r < n + 1 then matUP p n i ⟨r, h⟩ && matCP p n ⟨r, h⟩ k else false) = false :=
              xorNat_false _ _ (fun r hr => by
                have hlt : r < n + 1 := by omega
                simp [hlt, matUP, hip, show p ≠ r from by omega, show p ≠ 0 from by omega, show ¬ (p + 1 ≤ r) from by omega])
            have h1 : xorNat 1 (fun t => if h : p + t < n + 1 then matUP p n i ⟨p + t, h⟩ && matCP p n ⟨p + t, h⟩ k else false) = true := by
              simp [xorNat, hp_lt, hip, hkp, matUP, matCP, show p ≠ 0 from by omega, show ¬ (p < p) from Nat.lt_irrefl p]
            rw [hz0, h1, xor_false_l]
            have htail : xorNat (n - p) (fun t => if h : p + (1 + t) < n + 1 then
                matUP p n i ⟨p + (1 + t), h⟩ && matCP p n ⟨p + (1 + t), h⟩ k else false) =
                xorNat (q - 1) (fun _ => true) := by
              rw [hq_eq]
              apply xorNat_congr
              intro t ht
              have hlt : p + (1 + t) < n + 1 := by omega
              simp [hlt, matUP, matCP, hip, hkp,
                show p ≠ 0 from by omega, show p + 1 ≤ p + (1 + t) from by omega,
                show ¬ (p + (1 + t) < p) from by omega]
            rw [htail, xorNat_ones]
            unfold betaBool
            have h2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
            rcases h2 with h | h
            · have : (q - 1) % 2 = 1 := by omega
              simp [h, this, show p ≠ 0 from by omega]
            · have : (q - 1) % 2 = 0 := by omega
              simp [h, this, show p ≠ 0 from by omega]
          · simp only [hk0, hkp, ↓reduceIte]
            by_cases hkg : p + 1 ≤ k.val
            · -- Only r = p and r = k.val contribute, both `true`!
              have hsp : n + 1 = p + (1 + (n - p)) := by omega
              rw [xorNat_split hsp, xorNat_add]
              have hz0 : xorNat p (fun r => if h : r < n + 1 then matUP p n i ⟨r, h⟩ && matCP p n ⟨r, h⟩ k else false) = false :=
                xorNat_false _ _ (fun r hr => by
                  have hlt : r < n + 1 := by omega
                  simp [hlt, matUP, hip, show p ≠ r from by omega, show p ≠ 0 from by omega, show ¬ (p + 1 ≤ r) from by omega])
              have h1 : xorNat 1 (fun t => if h : p + t < n + 1 then matUP p n i ⟨p + t, h⟩ && matCP p n ⟨p + t, h⟩ k else false) = true := by
                simp [xorNat, hp_lt, hip, hk0, matUP, matCP, show p ≠ 0 from by omega,
                  show ¬ (p < p) from Nat.lt_irrefl p, show p ≤ k.val from by omega]
              have htail : xorNat (n - p) (fun t => if h : p + (1 + t) < n + 1 then
                  matUP p n i ⟨p + (1 + t), h⟩ && matCP p n ⟨p + (1 + t), h⟩ k else false) = true := by
                rw [xorNat_single (k := k.val - p - 1) (by omega)]
                · have hk1 : p + (1 + (k.val - p - 1)) = k.val := by omega
                  simp [hk1, k.isLt, matUP, matCP, hip, hkp, hkg, show p ≠ k.val from by omega,
                    show k.val ≠ 0 from by omega, show ¬ (k.val < p) from by omega]
                · intro t ht hne
                  have hlt : p + (1 + t) < n + 1 := by omega
                  simp [hlt, matUP, matCP, hip, hkp,
                    show ¬ (p + (1 + t) < p) from by omega,
                    show p + (1 + t) ≠ k.val from by omega]
              rw [hz0, h1, htail]; rfl
            · apply xorNat_false
              intro r hr
              by_cases hrp : r = p
              · simp [hrp, matUP, matCP, hip, hk0, show p ≠ 0 from by omega,
                  show ¬ (p < p) from Nat.lt_irrefl p, show ¬ (p ≤ k.val) from by omega]
              · by_cases hrg : p + 1 ≤ r
                · simp [hr, matUP, matCP, hip, hkp, hrg, show r ≠ 0 from by omega,
                    show ¬ (r < p) from by omega, show r ≠ p from by omega, show r ≠ k.val from by omega]
                · simp [hr, matUP, hip, show p ≠ r from by omega, show p ≠ 0 from by omega, hrg]
      · -- i ≠ 0, i ≠ p: row i of U is e_i!
        simp only [hi0, hip, ↓reduceIte]
        rw [xorNat_single (k := i.val) i.isLt]
        · simp [i.isLt, matUP]
        · intro r hr hne
          simp [hr, matUP, hi0, hip, hne.symm]
  -- Now multiply `UC * U^T`!
  funext i j
  change xorNat (n + 1) (fun k => if h : k < n + 1 then matMulBool (matUP p n) (matCP p n) i ⟨k, h⟩ && matUP p n j ⟨k, h⟩ else false) = _
  have hUCre : xorNat (n + 1) (fun k => if h : k < n + 1 then matMulBool (matUP p n) (matCP p n) i ⟨k, h⟩ && matUP p n j ⟨k, h⟩ else false) =
      xorNat (n + 1) (fun k => if h : k < n + 1 then
        (if i.val = 0 then if k = 0 then alphaBool p else decide (k = p)
         else if i.val = p then if k = 0 then true else if k = p then betaBool q else false
         else matCP p n i ⟨k, h⟩)
        && matUP p n j ⟨k, h⟩ else false) :=
    xorNat_congr (fun k hk => by simp only [hk, ↓reduceDIte, hUC i ⟨k, hk⟩])
  rw [hUCre]
  unfold matDP
  by_cases hi0 : i.val = 0
  · by_cases hj0 : j.val = 0
    · rw [xorNat_single (k := 0) (Nat.zero_lt_succ n)]
      · simp [hi0, hj0, matUP]
      · intro k hk hne
        simp only [hk, ↓reduceDIte, hi0, hj0, hne, ↓reduceIte, matUP, show 0 ≠ k from hne.symm]
        by_cases hkp : k = p
        · simp [hkp, show ¬ (p < p) from Nat.lt_irrefl p, show (0 : Nat) ≠ p from by omega]
        · simp [hkp]
    · by_cases hjp : j.val = p
      · rw [xorNat_single (k := p) hp_lt]
        · simp [hi0, hjp, hp_lt, matUP, show p ≠ 0 from by omega, show (0 : Nat) ≠ p from by omega]
        · intro k hk hne
          simp only [hk, ↓reduceDIte, hi0, hjp, ↓reduceIte, matUP, hne, decide_false]
          by_cases hk0 : k = 0
          · simp [hk0, show p ≠ 0 from by omega, show ¬ (p + 1 ≤ 0) from by omega]
          · simp [hk0]
      · -- j ≠ 0, j ≠ p: column j of U^T is e_j, and row 0 of UC has zeros off {0, p}!
        rw [xorNat_single (k := j.val) j.isLt]
        · simp [hi0, hj0, hjp, matUP, show (0 : Nat) ≠ j.val from by omega]
        · intro k hk hne; simp [hk, hj0, hjp, matUP, hne.symm]
  · by_cases hip : i.val = p
    · by_cases hj0 : j.val = 0
      · rw [xorNat_single (k := 0) (Nat.zero_lt_succ n)]
        · simp [hip, hj0, matUP, show p ≠ 0 from by omega, show (0 : Nat) ≠ p from by omega]
        · intro k hk hne
          simp only [hk, ↓reduceDIte, hip, hj0, hne, ↓reduceIte, matUP, show 0 ≠ k from hne.symm]
          by_cases hkp : k = p
          · simp [hkp, show ¬ (p < p) from Nat.lt_irrefl p, show (0 : Nat) ≠ p from by omega]
          · simp [hkp]
      · by_cases hjp : j.val = p
        · rw [xorNat_single (k := p) hp_lt]
          · simp [hip, hjp, hp_lt, matUP, show p ≠ 0 from by omega]
          · intro k hk hne
            simp only [hk, ↓reduceDIte, hip, hjp, hne, ↓reduceIte, matUP]
            by_cases hk0 : k = 0
            · simp [hk0, show p ≠ 0 from by omega, show ¬ (p + 1 ≤ 0) from by omega]
            · simp [hk0]
        · rw [xorNat_single (k := j.val) j.isLt]
          · simp [hip, hj0, hjp, matUP, show p ≠ j.val from by omega]
          · intro k hk hne; simp [hk, hj0, hjp, matUP, hne.symm]
    · -- i ≠ 0, i ≠ p
      by_cases hj0 : j.val = 0
      · by_cases hilt : i.val < p
        · -- Only k = 0 and k = i.val contribute, both `decide ((i.val - 1) % 2 = 0)`!
          rw [xorNat_succ_shift]
          have htail : xorNat n (fun t => if h : t + 1 < n + 1 then
              (if i.val = 0 then if t + 1 = 0 then alphaBool p else decide (t + 1 = p)
               else if i.val = p then if t + 1 = 0 then true else if t + 1 = p then betaBool q else false
               else matCP p n i ⟨t + 1, h⟩) && matUP p n j ⟨t + 1, h⟩ else false) =
              decide ((i.val - 1) % 2 = 0) := by
            rw [xorNat_single (k := i.val - 1) (by omega)]
            · have hi1 : i.val - 1 + 1 = i.val := by omega
              simp [hi1, i.isLt, hi0, hip, hj0, hilt, matUP, matCP,
                show 0 ≠ i.val from by omega, show 1 ≤ i.val from by omega]
            · intro t ht hne
              have hlt : t + 1 < n + 1 := by omega
              simp [hlt, hi0, hip, hilt, matCP, show i.val ≠ t + 1 from by omega]
          rw [htail]
          simp [hi0, hip, hj0, hilt, matUP, matCP]
        · -- i > p, j = 0: every k has either matC i k = 0 or matU 0 k = 0!
          have hz : xorNat (n + 1) (fun k => if h : k < n + 1 then
              (if i.val = 0 then if k = 0 then alphaBool p else decide (k = p)
               else if i.val = p then if k = 0 then true else if k = p then betaBool q else false
               else matCP p n i ⟨k, h⟩) && matUP p n j ⟨k, h⟩ else false) = false :=
            xorNat_false _ _ (fun k hk => by
              simp only [hk, ↓reduceDIte, hi0, hip, ↓reduceIte, matCP, hilt, matUP, hj0]
              by_cases hk0 : k = 0
              · simp [hk0, show (0 : Nat) ≠ p from by omega, hi0]
              · by_cases hklt : k < p
                · simp [hklt, show k ≠ p from by omega, show i.val ≠ k from by omega]
                · simp [hklt, show (0 : Nat) ≠ k from fun h => hk0 h.symm, show (0 : Nat) ≠ p from by omega])
          rw [hz]
          simp [hi0, hip, hj0]
      · by_cases hjp : j.val = p
        · by_cases hilt : i.val < p
          · have hz : xorNat (n + 1) (fun k => if h : k < n + 1 then
                (if i.val = 0 then if k = 0 then alphaBool p else decide (k = p)
                 else if i.val = p then if k = 0 then true else if k = p then betaBool q else false
                 else matCP p n i ⟨k, h⟩) && matUP p n j ⟨k, h⟩ else false) = false :=
              xorNat_false _ _ (fun k hk => by
                simp only [hk, ↓reduceDIte, hi0, hip, ↓reduceIte, matCP, hilt, matUP, hjp]
                by_cases hkp : k = p
                · simp [hkp, show p ≠ 0 from by omega, show i.val ≠ p from hip]
                · by_cases hkg : p + 1 ≤ k
                  · simp [hkg, show k ≠ 0 from by omega, show i.val ≠ k from by omega]
                  · simp [hkg, show p ≠ k from by omega, show p ≠ 0 from by omega])
            rw [hz]
            simp [hi0, hip, hjp]
          · -- i > p, j = p: k = p and k = i.val both give `true`, cancelling!
            have hsp : n + 1 = p + (1 + (n - p)) := by omega
            rw [xorNat_split hsp, xorNat_add]
            have hz0 : ∀ f : (k : Nat) → k < n + 1 → Bool, xorNat p (fun k => if h : k < n + 1 then f k h && matUP p n j ⟨k, h⟩ else false) = false :=
              fun f => xorNat_false _ _ (fun k hk => by
                have hlt : k < n + 1 := by omega
                simp [hlt, matUP, hjp, show p ≠ k from by omega, show p ≠ 0 from by omega, show ¬ (p + 1 ≤ k) from by omega])
            have h1 : xorNat 1 (fun t => if h : p + t < n + 1 then
                (if i.val = 0 then if p + t = 0 then alphaBool p else decide (p + t = p)
                 else if i.val = p then if p + t = 0 then true else if p + t = p then betaBool q else false
                 else matCP p n i ⟨p + t, h⟩) && matUP p n j ⟨p + t, h⟩ else false) = true := by
              simp [xorNat, hp_lt, hi0, hip, hilt, hjp, matUP, matCP]
            have htail : xorNat (n - p) (fun t => if h : p + (1 + t) < n + 1 then
                (if i.val = 0 then if p + (1 + t) = 0 then alphaBool p else decide (p + (1 + t) = p)
                 else if i.val = p then if p + (1 + t) = 0 then true else if p + (1 + t) = p then betaBool q else false
                 else matCP p n i ⟨p + (1 + t), h⟩) && matUP p n j ⟨p + (1 + t), h⟩ else false) = true := by
              rw [xorNat_single (k := i.val - p - 1) (by omega)]
              · have hi1 : p + (1 + (i.val - p - 1)) = i.val := by omega
                simp [hi1, i.isLt, hi0, hip, hilt, hjp, matUP, matCP, show p ≠ i.val from by omega,
                  show p + 1 ≤ i.val from by omega]
              · intro t ht hne
                have hlt : p + (1 + t) < n + 1 := by omega
                simp [hlt, hi0, hip, hilt, matCP,
                  show i.val ≠ p + (1 + t) from by omega]
            rw [hz0, h1, htail]
            simp [hi0, hip, hjp]
        · -- i ∉ {0, p}, j ∉ {0, p}: column j of U^T is e_j!
          rw [xorNat_single (k := j.val) j.isLt]
          · simp only [j.isLt, ↓reduceDIte, hi0, hip, hj0, hjp, ↓reduceIte, matUP, Bool.and_true,
              false_and, or_false]
            by_cases hilt : i.val < p
            · simp [matCP, hi0, hilt, hj0]
            · simp [matCP, hi0, hilt, hip, hjp]
          · intro k hk hne; simp [hk, hj0, hjp, matUP, hne.symm]

-- ============================================================================
-- Section 7: Exact Evaluation of detBool (matD n) and Main Theorem
-- ============================================================================

/-- Step 5: `detBool (matD n) = !(alphaBool (n / 2 + 1) && betaBool ((n + 1) / 2))` for `n ≥ 1`. -/
theorem step5_detBool_matD (n : Nat) (hn : 1 ≤ n) :
    detBool (matD n) = !(alphaBool (n / 2 + 1) && betaBool ((n + 1) / 2)) := by
  let p := n / 2 + 1
  let q := (n + 1) / 2
  have hp_lt : p < n + 1 := by omega
  let z0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let zp : Fin (n + 1) := ⟨p, hp_lt⟩
  let sw : Perm (n + 1) := Perm.swap z0 zp
  have hsw_ne_id : sw ≠ Perm.id (n + 1) := by
    intro h
    have h0 := congrArg (fun π => π.toFun z0) h
    dsimp only [sw, Perm.swap, Perm.id, z0, zp] at h0
    simp only [↓reduceIte] at h0
    have := congrArg Fin.val h0
    dsimp only [p] at this
    omega
  -- For any `σ`, the Leibniz product in `matD n` is `false` unless `σ = id` or `σ = sw`!
  let term : Perm (n + 1) → Bool := fun σ =>
    andNat (n + 1) (fun i => if h : i < n + 1 then matD n ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else true)
  have hterm_id : term (Perm.id (n + 1)) = (alphaBool p && betaBool q) := by
    apply Bool.eq_iff_iff.mpr
    dsimp only [term]
    rw [andNat_eq_true_iff, Bool.and_eq_true]
    constructor
    · intro h
      have h0 := h 0 (Nat.zero_lt_succ n)
      have hp' := h p hp_lt
      simp only [Nat.zero_lt_succ, hp_lt, ↓reduceDIte, Perm.id, matD, p,
        and_self, ↓reduceIte] at h0 hp'
      exact ⟨h0, hp'⟩
    · rintro ⟨ha, hb⟩ i hi
      simp only [hi, ↓reduceDIte, Perm.id, matD]
      by_cases hi0 : i = 0
      · simp [hi0, ha, p]
      · by_cases hip : i = p
        · simp [hip, hb, p, q]
        · simp [hi0, hip, p]
  have hterm_sw : term sw = true := by
    dsimp only [term]
    rw [andNat_eq_true_iff]
    intro i hi
    simp only [hi, ↓reduceDIte, matD, sw, Perm.swap, z0, zp]
    by_cases hi0 : i = 0
    · have h1 : (⟨i, hi⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
      simp [hi0, p]
    · by_cases hip : i = p
      · have h1 : (⟨i, hi⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun h => hi0 (congrArg Fin.val h)
        have h2 : (⟨i, hi⟩ : Fin (n + 1)) = ⟨p, hp_lt⟩ := Fin.ext hip
        simp [hip, p]
      · have h1 : (⟨i, hi⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun h => hi0 (congrArg Fin.val h)
        have h2 : (⟨i, hi⟩ : Fin (n + 1)) ≠ ⟨p, hp_lt⟩ := fun h => hip (congrArg Fin.val h)
        simp [h2, hi0, hip, p]
  have hterm_other : ∀ σ : Perm (n + 1), σ ≠ Perm.id (n + 1) → σ ≠ sw → term σ = false := by
    intro σ hnid hnsw
    cases htr : term σ
    · rfl
    · exfalso
      dsimp only [term] at htr
      rw [andNat_eq_true_iff] at htr
      have hfix_other : ∀ i : Fin (n + 1), i.val ≠ 0 → i.val ≠ p → σ.toFun i = i := by
        intro i hi0 hip
        have hi := htr i.val i.isLt
        dsimp only [p] at hip
        simp only [i.isLt, ↓reduceDIte, matD, hi0, hip, false_and, or_false, ↓reduceIte,
          decide_eq_true_eq] at hi
        exact Fin.ext hi.symm
      have h0_cases : (σ.toFun z0).val = 0 ∨ (σ.toFun z0).val = p := by
        have h0 := htr 0 (Nat.zero_lt_succ n)
        simp only [Nat.zero_lt_succ, ↓reduceDIte] at h0
        change matD n z0 (σ.toFun z0) = true at h0
        unfold matD at h0
        have hz0v : z0.val = 0 := rfl
        by_cases h00 : (σ.toFun z0).val = 0
        · left; exact h00
        · by_cases h0p : (σ.toFun z0).val = p
          · right; exact h0p
          · exfalso
            dsimp only [p] at h0p
            have h0ne : (0 : Nat) ≠ n / 2 + 1 := by omega
            simp only [hz0v, h00, Ne.symm h00, h0p, h0ne, true_and, false_and, or_false,
              ↓reduceIte, decide_false, Bool.false_eq_true] at h0
      rcases h0_cases with h00 | h0p
      · have hz0 : σ.toFun z0 = z0 := Fin.ext h00
        have hzp : σ.toFun zp = zp := by
          have hp' := htr p hp_lt
          simp only [hp_lt, ↓reduceDIte, matD] at hp'
          by_cases hpp : (σ.toFun ⟨p, hp_lt⟩).val = p
          · exact Fin.ext hpp
          · by_cases hp0 : (σ.toFun ⟨p, hp_lt⟩).val = 0
            · have hsame : σ.toFun zp = σ.toFun z0 := by rw [hz0]; exact Fin.ext hp0
              have := congrArg σ.invFun hsame
              rw [σ.left_inv, σ.left_inv] at this
              have := congrArg Fin.val this
              dsimp only [z0, zp, p] at this
              omega
            · dsimp only [p] at hpp
              simp [hpp, Ne.symm hpp, hp0, p] at hp'
        exact hnid (Perm.ext fun i => by
          by_cases hi0 : i.val = 0
          · have : i = z0 := Fin.ext hi0; rw [this, hz0]; rfl
          · by_cases hip : i.val = p
            · have : i = zp := Fin.ext hip; rw [this, hzp]; rfl
            · exact hfix_other i hi0 hip)
      · have hz0 : σ.toFun z0 = zp := Fin.ext h0p
        have hzp : σ.toFun zp = z0 := by
          have hp' := htr p hp_lt
          simp only [hp_lt, ↓reduceDIte, matD] at hp'
          by_cases hp0 : (σ.toFun ⟨p, hp_lt⟩).val = 0
          · exact Fin.ext hp0
          · by_cases hpp : (σ.toFun ⟨p, hp_lt⟩).val = p
            · have hsame : σ.toFun zp = σ.toFun z0 := by rw [hz0]; exact Fin.ext hpp
              have := congrArg σ.invFun hsame
              rw [σ.left_inv, σ.left_inv] at this
              have := congrArg Fin.val this
              dsimp only [z0, zp, p] at this
              omega
            · dsimp only [p] at hpp
              simp [hpp, Ne.symm hpp, hp0, p] at hp'
        exact hnsw (Perm.ext fun i => by
          dsimp only [sw, Perm.swap]
          by_cases hi0 : i.val = 0
          · have : i = z0 := Fin.ext hi0; simp [this, hz0]
          · by_cases hip : i.val = p
            · have h2 : i = zp := Fin.ext hip
              have h1 : zp ≠ z0 := fun h => by
                have := congrArg Fin.val h; dsimp only [z0, zp, p] at this; omega
              rw [h2]; simp [h1, hzp]
            · have h1 : i ≠ z0 := fun h => hi0 (congrArg Fin.val h)
              have h2 : i ≠ zp := fun h => hip (congrArg Fin.val h)
              simp [h1, h2, hfix_other i hi0 hip])
  -- Now evaluate `xorList (allPerms (n + 1)) term` by erasing `id` and `sw`!
  unfold detBool
  change xorList (allPerms (n + 1)) term = !(alphaBool p && betaBool q)
  have hid_mem : Perm.id (n + 1) ∈ allPerms (n + 1) := allPerms_complete _
  rw [xorList_erase hid_mem]
  have hsw_mem : sw ∈ (allPerms (n + 1)).erase (Perm.id (n + 1)) :=
    (List.mem_erase_of_ne hsw_ne_id).mpr (allPerms_complete _)
  rw [xorList_erase hsw_mem]
  have hrest : xorList (((allPerms (n + 1)).erase (Perm.id (n + 1))).erase sw) term = false := by
    apply xorList_false
    intro σ hσ
    have hnd1 : ((allPerms (n + 1)).erase (Perm.id (n + 1))).Nodup := (allPerms_nodup _).erase _
    have hnsw : σ ≠ sw := fun h => by
      subst h
      exact (List.Nodup.not_mem_erase hnd1) hσ
    have hσ1 : σ ∈ (allPerms (n + 1)).erase (Perm.id (n + 1)) := List.mem_of_mem_erase hσ
    have hnid : σ ≠ Perm.id (n + 1) := fun h => by
      subst h
      exact (List.Nodup.not_mem_erase (allPerms_nodup _)) hσ1
    exact hterm_other σ hnid hnsw
  rw [hterm_id, hterm_sw, hrest, xor_false_r]
  cases alphaBool p <;> cases betaBool q <;> rfl

/-- Step 6: Modulo-8 arithmetic classification. -/
theorem step6_mod8 (n : Nat) (_hn : 1 ≤ n) :
    (!(alphaBool (n / 2 + 1) && betaBool ((n + 1) / 2))) =
    decide (¬ (n % 8 = 1 ∨ n % 8 = 6)) := by
  unfold alphaBool betaBool
  have h8 : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
            n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases h8 with h | h | h | h | h | h | h | h
  · have h1 : (n / 2 + 1) % 4 = 1 := by omega
    have h2 : ((n + 1) / 2) % 2 = 0 := by omega
    simp [h, h1, h2]
  · have h1 : (n / 2 + 1) % 4 = 1 := by omega
    have h2 : ((n + 1) / 2) % 2 = 1 := by omega
    simp [h, h1, h2]
  · have h1 : (n / 2 + 1) % 4 = 2 := by omega
    have h2 : ((n + 1) / 2) % 2 = 1 := by omega
    simp [h, h1, h2]
  · have h1 : (n / 2 + 1) % 4 = 2 := by omega
    have h2 : ((n + 1) / 2) % 2 = 0 := by omega
    simp [h, h1, h2]
  · have h1 : (n / 2 + 1) % 4 = 3 := by omega
    have h2 : ((n + 1) / 2) % 2 = 0 := by omega
    simp [h, h1, h2]
  · have h1 : (n / 2 + 1) % 4 = 3 := by omega
    have h2 : ((n + 1) / 2) % 2 = 1 := by omega
    simp [h, h1, h2]
  · have h1 : (n / 2 + 1) % 4 = 0 := by omega
    have h2 : ((n + 1) / 2) % 2 = 1 := by omega
    simp [h, h1, h2]
  · have h1 : (n / 2 + 1) % 4 = 0 := by omega
    have h2 : ((n + 1) / 2) % 2 = 0 := by omega
    simp [h, h1, h2]

-- ============================================================================
-- Section 8: Flagship Theorems (Barry Conjecture 11, arXiv:2107.00442)
-- ============================================================================

/--
**Main Theorem (Paul Barry, `arXiv:2107.00442`, Conjecture 11):**
For every $n \in \mathbb{N}$, the Hankel determinant
$h_n = \det(a_{i+j})_{0 \le i,j \le n}$ of $A(x) = 1 - x + x^2 / r(x^2)$ satisfies
$$h_n \bmod 2 = \begin{cases} 0 & \text{if } n \equiv 1 \text{ or } 6 \pmod 8, \\ 1 & \text{otherwise.} \end{cases}$$
-/
theorem barry_conjecture_11 (n : Nat) :
    hankelTransform barrySeq n % 2 = if n % 8 = 1 ∨ n % 8 = 6 then 0 else 1 := by
  rw [oddInt_iff_emod]
  unfold hankelTransform
  rw [oddInt_detInt]
  cases n with
  | zero =>
    have h0 : detBool (fun i j : Fin 1 => oddInt (hankelMat barrySeq 0 i j)) = true := by
      rfl
    rw [h0]; rfl
  | succ m =>
    let n := m + 1
    have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
    rw [← detBool_conj _ (parityPerm n)]
    rw [← step3_LCLT n hn]
    rw [detBool_congr_unitLower (blockL n) (matC n) (blockL_diag n) (blockL_lower n)]
    rw [← detBool_congr_unitUpper (matU n) (matC n) (matU_diag n) (matU_upper n)]
    rw [step4_UCUT n hn]
    rw [step5_detBool_matD n hn]
    rw [step6_mod8 n hn]
    change (if decide (¬ (n % 8 = 1 ∨ n % 8 = 6)) = true then (1 : Int) else 0) =
      if n % 8 = 1 ∨ n % 8 = 6 then 0 else 1
    by_cases h : n % 8 = 1 ∨ n % 8 = 6 <;> simp [h]

/--
**Specification-Independent Formulation:**
For ANY integer sequences `r, c, a : ℕ → ℤ` satisfying the exact power-series specifications
of `arXiv:2107.00442` / PR `#10092`:
- `r(n) = 1` iff `∃ k, n = 2 * (2^k - 1)` (else `0`),
- `r * c = 1` in `ℤ⟦x⟧`,
- `a = 1 - x + x^2 * c`,
the Hankel transform `h_n = det(a_{i+j})_{0 ≤ i, j ≤ n}` vanishes mod 2 iff `n % 8 = 1 ∨ n % 8 = 6`.
-/
theorem barry_conjecture_11_general (r c a : Nat → Int)
    (hr : ∀ n, ((∃ k : Nat, n = 2 * (2 ^ k - 1)) → r n = 1) ∧
               ((¬ ∃ k : Nat, n = 2 * (2 ^ k - 1)) → r n = 0))
    (hc : ∀ n, cauchyProd r c n = if n = 0 then 1 else 0)
    (ha0 : a 0 = 1) (ha1 : a 1 = -1) (ha2 : ∀ n, a (n + 2) = c n)
    (n : Nat) :
    hankelTransform a n % 2 = if n % 8 = 1 ∨ n % 8 = 6 then 0 else 1 := by
  have hreq : r = rueppelSq := by
    funext m
    by_cases hex : ∃ k : Nat, m = 2 * (2 ^ k - 1)
    · rw [(hr m).1 hex, (rueppelSq_eq_one_iff m).mpr hex]
    · rw [(hr m).2 hex, (rueppelSq_eq_zero_iff m).mpr hex]
  subst hreq
  have hceq : c = rueppelSqInv := funext (rueppelSqInv_unique c hc)
  have haeq : a = barrySeq := by
    funext m
    cases m with
    | zero => exact ha0
    | succ m =>
      cases m with
      | zero => exact ha1
      | succ m => rw [ha2 m, hceq]; rfl
  rw [haeq]
  exact barry_conjecture_11 n

#print axioms barry_conjecture_11
#print axioms barry_conjecture_11_general

end BarryRueppelHankel
