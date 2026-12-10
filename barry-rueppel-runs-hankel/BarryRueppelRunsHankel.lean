/-
  Exact ℤ Hankel Transforms of Generalized Rueppel Sequences:
  Complete Standalone Lean 4.36.0 Proofs of Paul Barry's Conjectures 4, 13, 15, and 16
  (arXiv:2107.00442, "Conjectures and results on some generalized Rueppel sequences")

  Zero Mathlib, zero external imports (Init only), zero sorry, zero axiom, zero native_decide.
-/

namespace BarryRueppelRunsHankel

-- ============================================================================
-- Section 1: Basic Sums, Products, (-1)^k, and Cauchy Product over ℤ
-- ============================================================================

def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumNat k f + f k

def sumInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumInt k f + f k

def prodInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 1
  | k + 1 => prodInt k f * f k

def sumListInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumListInt xs f

def powNegOne (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

theorem powNegOne_zero : powNegOne 0 = 1 := rfl
theorem powNegOne_one : powNegOne 1 = -1 := rfl

theorem powNegOne_add (a b : Nat) : powNegOne (a + b) = powNegOne a * powNegOne b := by
  unfold powNegOne
  have h : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [h, ha, hb]

theorem powNegOne_mul_self (a : Nat) : powNegOne a * powNegOne a = 1 := by
  unfold powNegOne; split <;> decide

theorem powNegOne_sq (a : Nat) : powNegOne (a * a) = powNegOne a := by
  unfold powNegOne
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha
  · have h : a * a % 2 = 0 := by rw [Nat.mul_mod, ha]
    simp [ha, h]
  · have h : a * a % 2 = 1 := by rw [Nat.mul_mod, ha]
    simp [ha, h]

theorem powNegOne_mod2 {a b : Nat} (h : a % 2 = b % 2) : powNegOne a = powNegOne b := by
  unfold powNegOne; rw [h]

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih]; omega

theorem sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih]

theorem sumNat_even {n : Nat} {f : Nat → Nat} (h : ∀ i < n, f i % 2 = 0) :
    sumNat n f % 2 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    simp only [sumNat]; omega

theorem sumNat_comm (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumNat, sumNat_zero]
  | succ m ih =>
    simp only [sumNat, ih, sumNat_add]

theorem sumNat_single {n k : Nat} (hk : k < n) (f : Nat → Nat) :
    sumNat n (fun i => if i = k then f k else 0) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumNat]
    by_cases h : n = k
    · subst h
      have h0 : sumNat n (fun i => if i = n then f n else 0) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun i hi => by simp [Nat.ne_of_lt hi]), sumNat_zero]
      simp [h0]
    · have hk' : k < n := by omega
      simp [h, ih hk']

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih, Int.mul_add]

theorem prodInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    prodInt n f = prodInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodInt, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem prodInt_neg (n : Nat) (f : Nat → Int) :
    prodInt n (fun i => -f i) = powNegOne n * prodInt n f := by
  induction n with
  | zero => simp [prodInt, powNegOne]
  | succ n ih =>
    simp only [prodInt, ih]
    rw [powNegOne_add, powNegOne_one, Int.mul_neg]
    rw [Int.mul_assoc (powNegOne n) (-1) (prodInt n f * f n)]
    rw [Int.neg_one_mul, Int.mul_neg, Int.mul_assoc]

theorem prodInt_zero_of_exists {n : Nat} {f : Nat → Int} (k : Nat) (hk : k < n) (hf : f k = 0) :
    prodInt n f = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [prodInt]
    by_cases h : k = n
    · subst h; simp [hf]
    · rw [ih (by omega)]; simp

theorem prodInt_split (p q : Nat) (f : Nat → Int) :
    prodInt (p + q) f = prodInt p f * prodInt q (fun j => f (p + j)) := by
  induction q with
  | zero => simp [prodInt]
  | succ q ih =>
    rw [show p + (q + 1) = (p + q) + 1 by omega]
    simp only [prodInt, ih, Int.mul_assoc]

theorem sumListInt_congr {α : Type} {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x = g x) :
    sumListInt l f = sumListInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListInt, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumListInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumListInt l (fun x => f x + g x) = sumListInt l f + sumListInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt, ih]; omega

theorem sumListInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumListInt l (fun x => c * f x) = c * sumListInt l f := by
  induction l with
  | nil => simp [sumListInt]
  | cons x xs ih => simp only [sumListInt, ih, Int.mul_add]

theorem sumListInt_zero {α : Type} (l : List α) : sumListInt l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt, ih]; omega

theorem sumListInt_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    sumListInt (l₁ ++ l₂) f = sumListInt l₁ f + sumListInt l₂ f := by
  induction l₁ with
  | nil => simp [sumListInt]
  | cons x xs ih => simp only [List.cons_append, sumListInt, ih]; omega

theorem sumListInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumListInt (l.map g) f = sumListInt l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumListInt, ih]

theorem sumListInt_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    sumListInt (l.flatMap g) f = sumListInt l (fun x => sumListInt (g x) f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, sumListInt_append, sumListInt, ih]

theorem sumListInt_erase {α : Type} [DecidableEq α] {l : List α} {a : α}
    (hnd : l.Nodup) (ha : a ∈ l) (f : α → Int) :
    sumListInt l f = f a + sumListInt (l.erase a) f := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, sumListInt]
    · have hne : (x == a) = false := beq_false_of_ne hxa
      have ha' : a ∈ xs := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, sumListInt]
      rw [ih hnd.2 ha']
      omega

theorem mem_erase_nodup_iff {α : Type} [DecidableEq α] {l : List α} {x y : α}
    (hnd : l.Nodup) : y ∈ l.erase x ↔ y ≠ x ∧ y ∈ l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hy; exact ⟨fun h => hnd.1 (h ▸ hy), Or.inr hy⟩
      · rintro ⟨hne, rfl | hy⟩
        · exact absurd rfl hne
        · exact hy
    · have hne : (a == x) = false := beq_false_of_ne hax
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih hnd.2]
      constructor
      · rintro (rfl | ⟨hyx, hy⟩)
        · exact ⟨hax, Or.inl rfl⟩
        · exact ⟨hyx, Or.inr hy⟩
      · rintro ⟨hyx, rfl | hy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyx, hy⟩

theorem sumListInt_perm_eq {α : Type} [DecidableEq α] (l₁ l₂ : List α) (f : α → Int)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    sumListInt l₁ f = sumListInt l₂ f := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => exact absurd ((heq y).mpr (List.mem_cons_self ..)) (by simp)
  | cons x xs ih =>
    simp only [List.nodup_cons] at h1
    have hx2 : x ∈ l₂ := (heq x).mp (List.mem_cons_self ..)
    rw [sumListInt, sumListInt_erase h2 hx2 f]
    have hnd_er : (l₂.erase x).Nodup := h2.erase x
    have heq' : ∀ y, y ∈ xs ↔ y ∈ l₂.erase x := by
      intro y
      rw [mem_erase_nodup_iff h2]
      constructor
      · intro hy
        refine ⟨fun h => h1.1 (h ▸ hy), (heq y).mp (List.mem_cons_of_mem x hy)⟩
      · intro ⟨hne, hy2⟩
        cases List.mem_cons.mp ((heq y).mpr hy2) with
        | inl h => exact absurd h hne
        | inr h => exact h
    rw [ih (l₂.erase x) h1.2 hnd_er heq']

theorem sumListInt_bijection {α β : Type} [DecidableEq α] [DecidableEq β]
    (l₁ : List α) (l₂ : List β) (g : α → β) (g_inv : β → α)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hl : ∀ a ∈ l₁, g a ∈ l₂ ∧ g_inv (g a) = a)
    (hr : ∀ b ∈ l₂, g_inv b ∈ l₁ ∧ g (g_inv b) = b)
    (f₁ : α → Int) (f₂ : β → Int) (hf : ∀ a ∈ l₁, f₁ a = f₂ (g a)) :
    sumListInt l₁ f₁ = sumListInt l₂ f₂ := by
  rw [sumListInt_congr hf, ← sumListInt_map]
  apply sumListInt_perm_eq (l₁.map g) l₂ f₂
  · have hmap_nd : ∀ (l : List α), l.Nodup → (∀ a ∈ l, g_inv (g a) = a) → (l.map g).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd hinv
        simp only [List.nodup_cons, List.map_cons] at hnd ⊢
        refine ⟨?_, ih hnd.2 (fun a ha => hinv a (List.mem_cons_of_mem x ha))⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨y, hy, hgy⟩
        have hx := hinv x (List.mem_cons_self ..)
        have hy' := hinv y (List.mem_cons_of_mem x hy)
        have : y = x := by rw [← hy', hgy, hx]
        exact hnd.1 (this ▸ hy)
    exact hmap_nd l₁ h1 (fun a ha => (hl a ha).2)
  · exact h2
  · intro b
    constructor
    · intro hb
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact (hl a ha).1
    · intro hb
      exact List.mem_map.mpr ⟨g_inv b, (hr b hb).1, (hr b hb).2⟩

-- ============================================================================
-- Section 2: Permutations, `allPerms`, and Sign Homomorphism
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

theorem Perm.toFun_inj {n : Nat} (σ : Perm n) {i j : Fin n} (h : σ.toFun i = σ.toFun j) :
    i = j := by
  have := congrArg σ.invFun h
  rw [σ.left_inv, σ.left_inv] at this
  exact this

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
    · rw [ha]; by_cases hab : b = a <;> simp [hab]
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
       subst hi; simp [Nat.lt_irrefl],
   fun i => by
     dsimp only [f, g]
     by_cases h : i.val < n
     · simp only [h, ↓reduceDIte, (σ.invFun ⟨i.val, h⟩).isLt]
       apply Fin.ext
       have := congrArg Fin.val (σ.right_inv ⟨i.val, h⟩)
       exact this
     · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
       subst hi; simp [Nat.lt_irrefl]⟩

theorem Perm.comp_assoc {n : Nat} (α β γ : Perm n) :
    (α.comp β).comp γ = α.comp (β.comp γ) := Perm.ext (fun _ => rfl)

theorem Perm.id_comp {n : Nat} (σ : Perm n) : (Perm.id n).comp σ = σ := Perm.ext (fun _ => rfl)
theorem Perm.comp_id {n : Nat} (σ : Perm n) : σ.comp (Perm.id n) = σ := Perm.ext (fun _ => rfl)
theorem Perm.symm_comp {n : Nat} (σ : Perm n) : σ.symm.comp σ = Perm.id n :=
  Perm.ext (fun i => σ.left_inv i)
theorem Perm.comp_symm {n : Nat} (σ : Perm n) : σ.comp σ.symm = Perm.id n :=
  Perm.ext (fun i => σ.right_inv i)
theorem Perm.swap_self {n : Nat} (a : Fin n) : Perm.swap a a = Perm.id n :=
  Perm.ext (fun i => by dsimp [Perm.swap, Perm.id]; by_cases h : i = a <;> simp [h])
theorem Perm.swap_comm {n : Nat} (a b : Fin n) : Perm.swap a b = Perm.swap b a :=
  Perm.ext (fun i => by
    dsimp [Perm.swap]
    by_cases ha : i = a
    · subst ha; by_cases hab : i = b <;> simp [hab]
    · by_cases hb : i = b
      · subst hb; simp [ha]
      · simp [ha, hb])
theorem Perm.swap_comp_swap {n : Nat} (a b : Fin n) :
    (Perm.swap a b).comp (Perm.swap a b) = Perm.id n :=
  Perm.ext (fun i => (Perm.swap a b).left_inv i)
theorem Perm.lift_comp {n : Nat} (σ τ : Perm n) :
    Perm.lift (σ.comp τ) = (Perm.lift σ).comp (Perm.lift τ) := by
  apply Perm.ext; intro i
  dsimp only [Perm.lift, Perm.comp]
  by_cases h : i.val < n
  · simp [h, (τ.toFun ⟨i.val, h⟩).isLt]
  · simp [h, Nat.lt_irrefl]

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
    · right; exact ⟨⟨i.val, by omega⟩, ih ⟨i.val, by omega⟩, Fin.ext rfl⟩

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
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) (fun h => hnd_a (h ▸ hb)) x hxa hxb

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    simp only [finList, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
      have := congrArg Fin.val hj; dsimp only at this; omega
    · exact nodup_map_inj (f := fun i : Fin n => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)))
        (fun a b hab => Fin.ext (congrArg (@Fin.val (n + 1)) hab)) ih

def allPerms : (n : Nat) → List (Perm n)
  | 0 => [Perm.id 0]
  | n + 1 =>
    (finList (n + 1)).flatMap fun k =>
      (allPerms n).map fun σ => (Perm.swap k ⟨n, Nat.lt_succ_self n⟩).comp (Perm.lift σ)

theorem allPerms_complete {n : Nat} (τ : Perm n) : τ ∈ allPerms n := by
  induction n with
  | zero => simp only [allPerms, List.mem_singleton]; exact Perm.ext (fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [allPerms, List.mem_flatMap, List.mem_map]
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let k : Fin (n + 1) := τ.toFun last
    let ρ : Perm (n + 1) := (Perm.swap k last).comp τ
    have hρ_last : ρ.toFun last = last := by dsimp [ρ, Perm.comp, Perm.swap, k]; simp
    have hρ_inv_last : ρ.invFun last = last := by
      have := congrArg ρ.invFun hρ_last; rw [ρ.left_inv] at this; exact this.symm
    have hρ_lt : ∀ i : Fin n, (ρ.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
      intro i
      by_cases hlt : (ρ.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n
      · exact hlt
      · exfalso
        have heq : ρ.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = last := Fin.ext (by dsimp [last]; omega)
        have := congrArg ρ.invFun heq; rw [ρ.left_inv, hρ_inv_last] at this
        have := congrArg Fin.val this; dsimp [last] at this; omega
    have hρ_inv_lt : ∀ i : Fin n, (ρ.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
      intro i
      by_cases hlt : (ρ.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n
      · exact hlt
      · exfalso
        have heq : ρ.invFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = last := Fin.ext (by dsimp [last]; omega)
        have := congrArg ρ.toFun heq; rw [ρ.right_inv, hρ_last] at this
        have := congrArg Fin.val this; dsimp [last] at this; omega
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
    apply Perm.ext; intro i
    have hlift : (Perm.lift σ).toFun i = ρ.toFun i := by
      dsimp only [Perm.lift, σ]
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]
      · have hil : i = last := Fin.ext (by dsimp [last]; omega)
        subst hil; simp only [last, Nat.lt_irrefl, ↓reduceDIte]; exact hρ_last.symm
    dsimp only [Perm.comp]; rw [hlift]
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
      dsimp only [Perm.lift] at h2; simp only [i.isLt, ↓reduceDIte] at h2
      exact Fin.ext (@congrArg (Fin (n + 1)) Nat _ _ Fin.val h2)
    rw [allPerms]
    apply nodup_flatMap_aux (nodup_finList (n + 1))
    · intro k _; exact nodup_map_inj (fun σ₁ σ₂ h => (hinj k k σ₁ σ₂ h).2) ih
    · intro k₁ _ k₂ _ hne x hx₁ hx₂
      rcases List.mem_map.mp hx₁ with ⟨σ₁, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨σ₂, _, h2⟩
      exact hne (hinj k₂ k₁ σ₂ σ₁ h2).1.symm

-- Inversion count & Sign Homomorphism
def invInd {n : Nat} (σ : Perm n) (i j : Nat) : Nat :=
  if h : i < n ∧ j < n then
    if i < j ∧ (σ.toFun ⟨j, h.2⟩).val < (σ.toFun ⟨i, h.1⟩).val then 1 else 0
  else 0

def invCount {n : Nat} (σ : Perm n) : Nat :=
  sumNat n fun i => sumNat n fun j => invInd σ i j

def permSign {n : Nat} (σ : Perm n) : Int :=
  powNegOne (invCount σ)

theorem permSign_id (n : Nat) : permSign (Perm.id n) = 1 := by
  unfold permSign invCount
  have h0 : sumNat n (fun i => sumNat n (fun j => invInd (Perm.id n) i j)) = 0 := by
    rw [sumNat_congr (g := fun _ => 0) (fun i hi => by
      rw [sumNat_congr (g := fun _ => 0) (fun j hj => by
        unfold invInd Perm.id; simp only [hi, hj, and_self, ↓reduceDIte]
        split <;> omega), sumNat_zero]), sumNat_zero]
  rw [h0]; rfl

theorem invCount_comp_swap_lt {n : Nat} (σ : Perm n) (a b : Fin n) (hab : a.val < b.val) :
    (invCount (σ.comp (Perm.swap a b)) + invCount σ) % 2 = 1 := by
  let τ : Perm n := σ.comp (Perm.swap a b)
  let D : Nat → Nat → Nat := fun i j => invInd τ i j + invInd σ i j
  have hsum : invCount τ + invCount σ = sumNat n (fun i => sumNat n (fun j => D i j)) := by
    unfold invCount
    rw [← sumNat_add]
    exact sumNat_congr (fun i _ => (sumNat_add n _ _).symm)
  rw [hsum]
  -- Split D(i, j) = D_out(i, j) + D_ab(i, j) + D_one(i, j)
  let isAB : Nat → Bool := fun i => decide (i = a.val ∨ i = b.val)
  let Dout : Nat → Nat → Nat := fun i j => if !isAB i && !isAB j then D i j else 0
  let Dab : Nat → Nat → Nat := fun i j => if isAB i && isAB j then D i j else 0
  let Done : Nat → Nat → Nat := fun i j => if isAB i != isAB j then D i j else 0
  have hDsplit : ∀ i j, D i j = (Dout i j + Dab i j) + Done i j := by
    intro i j; dsimp only [Dout, Dab, Done]
    cases isAB i <;> cases isAB j <;> simp
  rw [sumNat_congr (fun i _ => sumNat_congr (fun j _ => hDsplit i j))]
  simp only [sumNat_add]
  -- Helper: evaluate τ.toFun on any fin
  have hτ_a : τ.toFun a = σ.toFun b := by
    dsimp [τ, Perm.comp, Perm.swap]; simp
  have hτ_b : τ.toFun b = σ.toFun a := by
    dsimp [τ, Perm.comp, Perm.swap]
    have hba : b ≠ a := fun h => by have := congrArg Fin.val h; omega
    simp [hba]
  have hτ_other : ∀ k : Fin n, k.val ≠ a.val → k.val ≠ b.val → τ.toFun k = σ.toFun k := by
    intro k hka hkb
    dsimp [τ, Perm.comp, Perm.swap]
    have h1 : k ≠ a := fun h => hka (congrArg Fin.val h)
    have h2 : k ≠ b := fun h => hkb (congrArg Fin.val h)
    simp [h1, h2]
  -- Part 1: Dout is even termwise
  have h1 : sumNat n (fun i => sumNat n (fun j => Dout i j)) % 2 = 0 := by
    apply sumNat_even; intro i hi
    apply sumNat_even; intro j hj
    dsimp only [Dout]
    by_cases hcond : (!isAB i && !isAB j) = true
    · simp only [hcond, ↓reduceIte, D]
      have hia : i ≠ a.val := by simp [isAB] at hcond; exact hcond.1.1
      have hib : i ≠ b.val := by simp [isAB] at hcond; exact hcond.1.2
      have hja : j ≠ a.val := by simp [isAB] at hcond; exact hcond.2.1
      have hjb : j ≠ b.val := by simp [isAB] at hcond; exact hcond.2.2
      have heq : invInd τ i j = invInd σ i j := by
        unfold invInd
        simp only [hi, hj, and_self, ↓reduceDIte, hτ_other ⟨i, hi⟩ hia hib, hτ_other ⟨j, hj⟩ hja hjb]
      omega
    · simp [hcond]
  -- Part 2: Dab equals 1 (only (a, b) is nonzero!)
  have hDab_val : ∀ i < n, ∀ j < n, Dab i j = if i = a.val ∧ j = b.val then 1 else 0 := by
    intro i hi j hj
    dsimp only [Dab]
    by_cases hcond : (isAB i && isAB j) = true
    · simp only [hcond, ↓reduceIte, D]
      have hiab : i = a.val ∨ i = b.val := by simp [isAB] at hcond; exact hcond.1
      have hjab : j = a.val ∨ j = b.val := by simp [isAB] at hcond; exact hcond.2
      rcases hiab with rfl | rfl <;> rcases hjab with rfl | rfl
      · unfold invInd; simp only [hi, and_self, ↓reduceDIte]
        have hneab : a.val ≠ b.val := by omega
        simp only [hneab, and_false, ↓reduceIte]; split <;> split <;> omega
      · have hne : (σ.toFun a).val ≠ (σ.toFun b).val := by
          intro h
          have : a = b := σ.toFun_inj (Fin.ext h)
          have := congrArg Fin.val this; omega
        have hia : (⟨a.val, hi⟩ : Fin n) = a := Fin.ext rfl
        have hjb : (⟨b.val, hj⟩ : Fin n) = b := Fin.ext rfl
        unfold invInd
        simp only [hi, hj, and_self, ↓reduceDIte, hia, hjb, hτ_a, hτ_b, hab, true_and, ↓reduceIte]
        split <;> split <;> omega
      · unfold invInd; simp only [hi, hj, and_self, ↓reduceDIte]; split <;> split <;> split <;> omega
      · unfold invInd; simp only [hi, and_self, ↓reduceDIte]
        have hneba : b.val ≠ a.val := by omega
        simp only [hneba, false_and, ↓reduceIte]; split <;> split <;> omega
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i h; exfalso; simp [isAB, h.1, h.2] at hcond
      · rfl
  have h2 : sumNat n (fun i => sumNat n (fun j => Dab i j)) = 1 := by
    rw [sumNat_congr (fun i hi => sumNat_congr (fun j hj => hDab_val i hi j hj))]
    have hinner : ∀ i < n, sumNat n (fun j => if i = a.val ∧ j = b.val then 1 else 0) =
        if i = a.val then 1 else 0 := by
      intro i _
      by_cases hia : i = a.val
      · subst hia
        rw [sumNat_congr (g := fun j => if j = b.val then 1 else 0) (fun j _ => by simp only [true_and])]
        simp only [↓reduceIte]
        exact sumNat_single b.isLt (fun _ => 1)
      · rw [sumNat_congr (g := fun _ => 0) (fun j _ => by simp [hia]), sumNat_zero]
        simp [hia]
    rw [sumNat_congr hinner]
    exact sumNat_single a.isLt (fun _ => 1)
  -- Part 3: Done is even (group by the single index k ∉ {a, b})
  have h3 : sumNat n (fun i => sumNat n (fun j => Done i j)) % 2 = 0 := by
    let DoneL : Nat → Nat → Nat := fun i j => if isAB i && !isAB j then D i j else 0
    let DoneR : Nat → Nat → Nat := fun i j => if !isAB i && isAB j then D i j else 0
    have hsplit3 : ∀ i j, Done i j = DoneL i j + DoneR i j := by
      intro i j; dsimp only [Done, DoneL, DoneR]; cases isAB i <;> cases isAB j <;> simp
    rw [sumNat_congr (fun i _ => sumNat_congr (fun j _ => hsplit3 i j))]
    simp only [sumNat_add]
    rw [sumNat_comm n n DoneL]
    rw [← sumNat_add]
    apply sumNat_even; intro k hk
    by_cases hkab : isAB k = true
    · have hz1 : sumNat n (fun i => DoneL i k) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun i _ => by simp [DoneL, hkab]), sumNat_zero]
      have hz2 : sumNat n (fun j => DoneR k j) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun j _ => by simp [DoneR, hkab]), sumNat_zero]
      change (sumNat n (fun i => DoneL i k) + sumNat n (fun j => DoneR k j)) % 2 = 0
      rw [hz1, hz2]
    · have hka : k ≠ a.val := by simp [isAB] at hkab; exact hkab.1
      have hkb : k ≠ b.val := by simp [isAB] at hkab; exact hkab.2
      have hkabF : isAB k = false := by cases h : isAB k <;> simp_all
      have hL : sumNat n (fun i => DoneL i k) = D a.val k + D b.val k := by
        have hstep : ∀ i < n, DoneL i k = (if i = a.val then D a.val k else 0) +
            (if i = b.val then D b.val k else 0) := by
          intro i _
          dsimp only [DoneL]; rw [hkabF]
          by_cases hia : i = a.val
          · subst hia; have hne : a.val ≠ b.val := by omega
            simp [isAB, hne]
          · by_cases hib : i = b.val
            · subst hib; simp [isAB, hia]
            · simp [isAB, hia, hib]
        rw [sumNat_congr hstep, sumNat_add, sumNat_single a.isLt (fun _ => D a.val k),
          sumNat_single b.isLt (fun _ => D b.val k)]
      have hR : sumNat n (fun j => DoneR k j) = D k a.val + D k b.val := by
        have hstep : ∀ j < n, DoneR k j = (if j = a.val then D k a.val else 0) +
            (if j = b.val then D k b.val else 0) := by
          intro j _
          dsimp only [DoneR]; rw [hkabF]
          by_cases hja : j = a.val
          · subst hja; have hne : a.val ≠ b.val := by omega
            simp [isAB, hne]
          · by_cases hjb : j = b.val
            · subst hjb; simp [isAB, hja]
            · simp [isAB, hja, hjb]
        rw [sumNat_congr hstep, sumNat_add, sumNat_single a.isLt (fun _ => D k a.val),
          sumNat_single b.isLt (fun _ => D k b.val)]
      rw [hL, hR]
      -- Now check parity of D a k + D b k + D k a + D k b for k ∉ {a, b}!
      have hfk : τ.toFun ⟨k, hk⟩ = σ.toFun ⟨k, hk⟩ := hτ_other ⟨k, hk⟩ hka hkb
      have hnea : (σ.toFun ⟨k, hk⟩).val ≠ (σ.toFun a).val := by
        intro h; have := σ.toFun_inj (Fin.ext h); have := congrArg Fin.val this; exact hka this
      have hneb : (σ.toFun ⟨k, hk⟩).val ≠ (σ.toFun b).val := by
        intro h; have := σ.toFun_inj (Fin.ext h); have := congrArg Fin.val this; exact hkb this
      have ha_fin : (⟨a.val, a.isLt⟩ : Fin n) = a := Fin.ext rfl
      have hb_fin : (⟨b.val, b.isLt⟩ : Fin n) = b := Fin.ext rfl
      dsimp only [D]; unfold invInd
      simp only [a.isLt, b.isLt, hk, and_self, ↓reduceDIte, ha_fin, hb_fin, hτ_a, hτ_b, hfk]
      split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega
  change ((sumNat n (fun i => sumNat n (fun j => Dout i j)) +
      sumNat n (fun i => sumNat n (fun j => Dab i j))) +
      sumNat n (fun i => sumNat n (fun j => Done i j))) % 2 = 1
  omega

theorem permSign_comp_swap {n : Nat} (σ : Perm n) {a b : Fin n} (hab : a ≠ b) :
    permSign (σ.comp (Perm.swap a b)) = -permSign σ := by
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hpar : (invCount (σ.comp (Perm.swap a b)) + invCount σ) % 2 = 1 := by
    by_cases hlt : a.val < b.val
    · exact invCount_comp_swap_lt σ a b hlt
    · rw [Perm.swap_comm]
      exact invCount_comp_swap_lt σ b a (by omega)
  unfold permSign powNegOne
  split <;> split <;> omega

theorem invCount_lift {n : Nat} (σ : Perm n) : invCount (Perm.lift σ) = invCount σ := by
  unfold invCount
  rw [sumNat]
  have hlast_row : sumNat (n + 1) (fun j => invInd (Perm.lift σ) n j) = 0 := by
    rw [sumNat_congr (g := fun _ => 0) (fun j hj => by
      unfold invInd; simp only [Nat.lt_succ_self, hj, and_self, ↓reduceDIte]
      split <;> omega), sumNat_zero]
  rw [hlast_row, Nat.add_zero]
  apply sumNat_congr; intro i hi
  simp only [sumNat]
  have hlast_col : invInd (Perm.lift σ) i n = 0 := by
    unfold invInd
    simp only [Nat.lt_succ_of_lt hi, Nat.lt_succ_self, and_self, ↓reduceDIte]
    dsimp only [Perm.lift]
    simp only [hi, Nat.lt_irrefl, ↓reduceDIte]
    have hlt := (σ.toFun ⟨i, hi⟩).isLt
    split <;> omega
  rw [hlast_col, Nat.add_zero]
  apply sumNat_congr; intro j hj
  unfold invInd
  simp only [Nat.lt_succ_of_lt hi, Nat.lt_succ_of_lt hj, hi, hj, and_self, ↓reduceDIte]
  dsimp only [Perm.lift]
  simp only [hi, hj, ↓reduceDIte]

theorem permSign_lift {n : Nat} (σ : Perm n) : permSign (Perm.lift σ) = permSign σ := by
  unfold permSign; rw [invCount_lift]

theorem permSign_swap_comp {n : Nat} {a b : Fin n} (hab : a ≠ b) (σ : Perm n) :
    permSign ((Perm.swap a b).comp σ) = -permSign σ := by
  -- Use σ = (swap a b) ∘ ((swap a b) ∘ σ) and induction? Better: conjugate!
  -- Wait: swap a b ∘ σ = σ ∘ swap (σ⁻¹ a) (σ⁻¹ b)!
  have hconj : (Perm.swap a b).comp σ = σ.comp (Perm.swap (σ.invFun a) (σ.invFun b)) := by
    apply Perm.ext; intro i
    dsimp only [Perm.comp, Perm.swap]
    by_cases h1 : σ.toFun i = a
    · have h1' : i = σ.invFun a := by rw [← h1, σ.left_inv]
      rw [h1, h1']; simp [σ.right_inv]
    · have h1' : i ≠ σ.invFun a := fun h => h1 (by rw [h, σ.right_inv])
      by_cases h2 : σ.toFun i = b
      · have h2' : i = σ.invFun b := by rw [← h2, σ.left_inv]
        have hba : b ≠ a := fun h => h1 (h2.trans h)
        have hba' : σ.invFun b ≠ σ.invFun a := fun h => h1' (h2'.trans h)
        rw [h2, h2']; simp [hba, hba', σ.right_inv]
      · have h2' : i ≠ σ.invFun b := fun h => h2 (by rw [h, σ.right_inv])
        simp [h1, h1', h2, h2']
  rw [hconj]
  apply permSign_comp_swap
  intro heq
  apply hab
  have := congrArg σ.toFun heq
  rw [σ.right_inv, σ.right_inv] at this
  exact this

def applySwaps {n : Nat} : List (Fin n × Fin n) → Perm n
  | [] => Perm.id n
  | (a, b) :: rest => (Perm.swap a b).comp (applySwaps rest)

theorem lift_swap {n : Nat} (a b : Fin n) :
    Perm.lift (Perm.swap a b) =
    Perm.swap ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := by
  apply Perm.ext; intro i; apply Fin.ext
  dsimp only [Perm.lift, Perm.swap]
  by_cases hi : i.val < n
  · simp only [hi, ↓reduceDIte]
    by_cases ha : i.val = a.val
    · have ha1 : (⟨i.val, hi⟩ : Fin n) = a := Fin.ext ha
      have ha2 : i = ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ := Fin.ext ha
      simp only [ha1, ↓reduceIte]; simp only [ha2, ↓reduceIte]
    · have ha1 : (⟨i.val, hi⟩ : Fin n) ≠ a := fun h => ha (congrArg Fin.val h)
      have ha2 : i ≠ ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ := fun h => ha (congrArg Fin.val h)
      simp only [ha1, ↓reduceIte]; simp only [ha2, ↓reduceIte]
      by_cases hb : i.val = b.val
      · have hb1 : (⟨i.val, hi⟩ : Fin n) = b := Fin.ext hb
        have hb2 : i = ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := Fin.ext hb
        simp only [hb1, ↓reduceIte]; simp only [hb2, ↓reduceIte]
      · have hb1 : (⟨i.val, hi⟩ : Fin n) ≠ b := fun h => hb (congrArg Fin.val h)
        have hb2 : i ≠ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := fun h => hb (congrArg Fin.val h)
        simp only [hb1, ↓reduceIte]; simp only [hb2, ↓reduceIte]
  · have ha2 : i ≠ ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ := fun h => hi (by rw [h]; exact a.isLt)
    have hb2 : i ≠ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := fun h => hi (by rw [h]; exact b.isLt)
    simp only [hi, ha2, hb2, ↓reduceDIte, ↓reduceIte]
    have := i.isLt; omega

theorem lift_applySwaps {n : Nat} (L : List (Fin n × Fin n)) :
    Perm.lift (applySwaps L) =
    applySwaps (L.map fun p => (⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩)) := by
  induction L with
  | nil =>
    apply Perm.ext; intro i
    simp only [List.map_nil, applySwaps, Perm.lift, Perm.id]
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]; exact Fin.ext (by have := i.isLt; dsimp; omega)
  | cons p ps ih =>
    simp only [applySwaps, List.map_cons, Perm.lift_comp, lift_swap, ih]

theorem perm_eq_applySwaps {n : Nat} (τ : Perm n) :
    ∃ L : List (Fin n × Fin n), τ = applySwaps L := by
  induction n with
  | zero => exact ⟨[], Perm.ext (fun i => Fin.elim0 i)⟩
  | succ m ih =>
    have hmem := allPerms_complete τ
    simp only [allPerms, List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨k, _, ρ, _, hτ⟩
    rcases ih ρ with ⟨L, rfl⟩
    refine ⟨(k, ⟨m, Nat.lt_succ_self m⟩) :: L.map (fun p =>
      (⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩)), ?_⟩
    rw [← hτ, applySwaps, ← lift_applySwaps]

theorem permSign_comp_applySwaps {n : Nat} (σ : Perm n) (L : List (Fin n × Fin n)) :
    permSign (σ.comp (applySwaps L)) = permSign σ * permSign (applySwaps L) := by
  induction L generalizing σ with
  | nil => simp [applySwaps, Perm.comp_id, permSign_id]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [applySwaps]
    rw [← Perm.comp_assoc, ih (σ.comp (Perm.swap a b))]
    by_cases hab : a = b
    · subst hab
      rw [Perm.swap_self, Perm.comp_id, Perm.id_comp]
    · rw [permSign_comp_swap σ hab, permSign_swap_comp hab, Int.neg_mul, Int.mul_neg]

theorem permSign_comp {n : Nat} (σ τ : Perm n) :
    permSign (σ.comp τ) = permSign σ * permSign τ := by
  rcases perm_eq_applySwaps τ with ⟨L, rfl⟩
  exact permSign_comp_applySwaps σ L

theorem permSign_symm {n : Nat} (σ : Perm n) : permSign σ.symm = permSign σ := by
  have h := permSign_comp σ.symm σ
  rw [Perm.symm_comp, permSign_id] at h
  have h1 : permSign σ = 1 ∨ permSign σ = -1 := by
    unfold permSign powNegOne; split <;> simp
  have h2 : permSign σ.symm = 1 ∨ permSign σ.symm = -1 := by
    unfold permSign powNegOne; split <;> simp
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all

-- ============================================================================
-- Section 3: Exact ℤ Leibniz Determinant and Invariances
-- ============================================================================

def detInt {n : Nat} (M : Fin n → Fin n → Int) : Int :=
  sumListInt (allPerms n) fun σ =>
    permSign σ * prodInt n (fun i => if h : i < n then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1)

theorem prodInt_factor {m p : Nat} (hp : p < m) (w : Nat → Int) :
    prodInt m w = w p * prodInt m (fun i => if i = p then 1 else w i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [prodInt]
    by_cases hpm : p = m
    · subst hpm
      simp only [↓reduceIte, Int.mul_one]
      rw [Int.mul_comm]
      congr 1
      exact prodInt_congr (fun i hi => by simp [Nat.ne_of_lt hi])
    · rw [ih (by omega), Int.mul_assoc]
      simp [Ne.symm hpm]

theorem prodInt_swap_two {n x y : Nat} (hx : x < n) (hy : y < n)
    (u v : Nat → Int) (hxy : u x = v y) (hyx : u y = v x)
    (hrest : ∀ i < n, i ≠ x → i ≠ y → u i = v i) :
    prodInt n u = prodInt n v := by
  by_cases hxe : x = y
  · subst hxe
    exact prodInt_congr (fun i hi => by
      by_cases hix : i = x
      · subst hix; exact hxy
      · exact hrest i hi hix hix)
  · rw [prodInt_factor hx u, prodInt_factor hy (fun i => if i = x then 1 else u i)]
    rw [prodInt_factor hy v, prodInt_factor hx (fun i => if i = y then 1 else v i)]
    simp only [hxe, Ne.symm hxe, ↓reduceIte]
    have hmid : prodInt n (fun i => if i = y then 1 else if i = x then 1 else u i) =
        prodInt n (fun i => if i = x then 1 else if i = y then 1 else v i) := by
      apply prodInt_congr; intro i hi
      by_cases hix : i = x
      · subst hix; simp [hxe]
      · by_cases hiy : i = y
        · subst hiy; simp [hix]
        · simp [hix, hiy, hrest i hi hix hiy]
    rw [hmid, hxy, hyx, Int.mul_left_comm]

theorem prodInt_perm {n : Nat} (π : Perm n) (f : Fin n → Int) :
    prodInt n (fun i => if h : i < n then f (π.toFun ⟨i, h⟩) else 1) =
    prodInt n (fun i => if h : i < n then f ⟨i, h⟩ else 1) := by
  rcases perm_eq_applySwaps π with ⟨L, rfl⟩
  induction L with
  | nil => simp [applySwaps, Perm.id]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [applySwaps]
    let σ := applySwaps ps
    have hconj : (Perm.swap a b).comp σ = σ.comp (Perm.swap (σ.invFun a) (σ.invFun b)) := by
      apply Perm.ext; intro i
      dsimp only [Perm.comp, Perm.swap]
      by_cases h1 : σ.toFun i = a
      · have h1' : i = σ.invFun a := by rw [← h1, σ.left_inv]
        rw [h1, h1']; simp only [↓reduceIte, σ.right_inv]
      · have h1' : i ≠ σ.invFun a := fun h => h1 (by rw [h, σ.right_inv])
        by_cases h2 : σ.toFun i = b
        · have h2' : i = σ.invFun b := by rw [← h2, σ.left_inv]
          have hba : b ≠ a := fun h => h1 (h2.trans h)
          have hba' : σ.invFun b ≠ σ.invFun a := fun h => h1' (h2'.trans h)
          rw [h2, h2']; simp only [hba, hba', ↓reduceIte, σ.right_inv]
        · have h2' : i ≠ σ.invFun b := fun h => h2 (by rw [h, σ.right_inv])
          simp only [h1, h1', h2, h2', ↓reduceIte]
    rw [hconj]
    let x := σ.invFun a
    let y := σ.invFun b
    have hstep : prodInt n (fun i => if h : i < n then f ((σ.comp (Perm.swap x y)).toFun ⟨i, h⟩) else 1) =
        prodInt n (fun i => if h : i < n then f (σ.toFun ⟨i, h⟩) else 1) := by
      apply prodInt_swap_two x.isLt y.isLt
      · simp only [x.isLt, y.isLt, ↓reduceDIte]
        have hx : (⟨x.val, x.isLt⟩ : Fin n) = x := Fin.ext rfl
        have hy : (⟨y.val, y.isLt⟩ : Fin n) = y := Fin.ext rfl
        dsimp only [Perm.comp, Perm.swap]; rw [hx, hy]; simp
      · simp only [x.isLt, y.isLt, ↓reduceDIte]
        have hx : (⟨x.val, x.isLt⟩ : Fin n) = x := Fin.ext rfl
        have hy : (⟨y.val, y.isLt⟩ : Fin n) = y := Fin.ext rfl
        dsimp only [Perm.comp, Perm.swap]; rw [hx, hy]
        by_cases hxy : y = x <;> simp [hxy]
      · intro i hi hix hiy
        simp only [hi, ↓reduceDIte]
        have h1 : (⟨i, hi⟩ : Fin n) ≠ x := fun h => hix (congrArg Fin.val h)
        have h2 : (⟨i, hi⟩ : Fin n) ≠ y := fun h => hiy (congrArg Fin.val h)
        dsimp only [Perm.comp, Perm.swap]; simp [h1, h2]
    rw [hstep]
    exact ih

theorem detInt_transpose {n : Nat} (M : Fin n → Fin n → Int) :
    detInt (fun i j => M j i) = detInt M := by
  unfold detInt
  apply sumListInt_bijection (allPerms n) (allPerms n) Perm.symm Perm.symm
    (allPerms_nodup n) (allPerms_nodup n)
    (fun σ _ => ⟨allPerms_complete σ.symm, Perm.ext (fun _ => rfl)⟩)
    (fun σ _ => ⟨allPerms_complete σ.symm, Perm.ext (fun _ => rfl)⟩)
  intro σ _
  rw [permSign_symm]
  congr 1
  have hp := prodInt_perm σ (fun j => M j (σ.symm.toFun j))
  rw [← hp]
  apply prodInt_congr; intro i hi
  simp only [hi, ↓reduceDIte]
  dsimp only [Perm.symm]
  rw [σ.left_inv]

theorem detInt_conj {n : Nat} (M : Fin n → Fin n → Int) (π : Perm n) :
    detInt (fun i j => M (π.toFun i) (π.toFun j)) = detInt M := by
  unfold detInt
  let g : Perm n → Perm n := fun σ => (π.comp σ).comp π.symm
  let ginv : Perm n → Perm n := fun τ => (π.symm.comp τ).comp π
  apply sumListInt_bijection (allPerms n) (allPerms n) g ginv
    (allPerms_nodup n) (allPerms_nodup n)
    (fun σ _ => ⟨allPerms_complete (g σ), by
      dsimp only [g, ginv]
      rw [Perm.comp_assoc, Perm.comp_assoc, Perm.symm_comp, Perm.comp_id,
        ← Perm.comp_assoc, Perm.symm_comp, Perm.id_comp]⟩)
    (fun τ _ => ⟨allPerms_complete (ginv τ), by
      dsimp only [g, ginv]
      rw [Perm.comp_assoc, Perm.comp_assoc, Perm.comp_symm, Perm.comp_id,
        ← Perm.comp_assoc, Perm.comp_symm, Perm.id_comp]⟩)
  intro σ _
  have hsign : permSign (g σ) = permSign σ := by
    dsimp only [g]
    rw [permSign_comp, permSign_comp, permSign_symm]
    have hsq : permSign π * permSign π = 1 := powNegOne_mul_self (invCount π)
    rw [Int.mul_comm (permSign π) (permSign σ), Int.mul_assoc, hsq, Int.mul_one]
  rw [hsign]
  congr 1
  have hp := prodInt_perm π (fun i => M i ((g σ).toFun i))
  rw [← hp]
  apply prodInt_congr; intro i hi
  simp only [hi, ↓reduceDIte]
  dsimp only [g, Perm.comp, Perm.symm]
  rw [π.left_inv]

theorem detInt_neg {n : Nat} (M : Fin n → Fin n → Int) :
    detInt (fun i j => -M i j) = powNegOne n * detInt M := by
  unfold detInt
  rw [← sumListInt_mul_left]
  apply sumListInt_congr; intro σ _
  have h1 : prodInt n (fun i => if h : i < n then -M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1) =
      prodInt n (fun i => -(if h : i < n then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1)) := by
    apply prodInt_congr; intro i hi; simp [hi]
  rw [h1, prodInt_neg]
  rw [← Int.mul_assoc, Int.mul_comm (permSign σ) (powNegOne n), Int.mul_assoc]

-- ============================================================================
-- Section 4: Row Operations, Unit-Triangular Invariance & Zero-Block Formulas
-- ============================================================================

theorem detInt_congr {n : Nat} {M N : Fin n → Fin n → Int}
    (h : ∀ i j, M i j = N i j) : detInt M = detInt N := by
  unfold detInt
  apply sumListInt_congr; intro σ _
  congr 1
  apply prodInt_congr; intro i hi
  simp only [hi, ↓reduceDIte, h]

theorem detInt_swap_rows {n : Nat} (M : Fin n → Fin n → Int) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) :
    detInt (fun i j => M ((Perm.swap r₁ r₂).toFun i) j) = -detInt M := by
  unfold detInt
  have hneg : -sumListInt (allPerms n) (fun σ =>
      permSign σ * prodInt n (fun i => if h : i < n then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1)) =
      sumListInt (allPerms n) (fun σ =>
      (-permSign σ) * prodInt n (fun i => if h : i < n then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1)) := by
    rw [show -sumListInt (allPerms n) (fun σ =>
      permSign σ * prodInt n (fun i => if h : i < n then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1)) =
      (-1) * sumListInt (allPerms n) (fun σ =>
      permSign σ * prodInt n (fun i => if h : i < n then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1)) by omega]
    rw [← sumListInt_mul_left]
    apply sumListInt_congr; intro σ _
    rw [← Int.mul_assoc, Int.neg_one_mul]
  rw [hneg]
  let g : Perm n → Perm n := fun σ => σ.comp (Perm.swap r₁ r₂)
  apply sumListInt_bijection (allPerms n) (allPerms n) g g
    (allPerms_nodup n) (allPerms_nodup n)
    (fun σ _ => ⟨allPerms_complete (g σ), by
      dsimp only [g]; rw [Perm.comp_assoc, Perm.swap_comp_swap, Perm.comp_id]⟩)
    (fun τ _ => ⟨allPerms_complete (g τ), by
      dsimp only [g]; rw [Perm.comp_assoc, Perm.swap_comp_swap, Perm.comp_id]⟩)
  intro σ _
  dsimp only [g]
  rw [permSign_comp_swap σ hne]
  have hnn : - -permSign σ = permSign σ := by omega
  rw [hnn]
  congr 1
  have hp := prodInt_perm (Perm.swap r₁ r₂) (fun i => M i ((σ.comp (Perm.swap r₁ r₂)).toFun i))
  rw [← hp]
  apply prodInt_congr; intro i hi
  simp only [hi, ↓reduceDIte]
  dsimp only [Perm.comp]
  have hsq : (Perm.swap r₁ r₂).toFun ((Perm.swap r₁ r₂).toFun ⟨i, hi⟩) = ⟨i, hi⟩ := by
    have := congrArg (fun p : Perm n => p.toFun ⟨i, hi⟩) (Perm.swap_comp_swap r₁ r₂)
    exact this
  rw [hsq]

theorem detInt_eq_zero_of_eq_rows {n : Nat} (M : Fin n → Fin n → Int)
    {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) (heq : ∀ j, M r₁ j = M r₂ j) :
    detInt M = 0 := by
  have hsw := detInt_swap_rows M hne
  have hsame : detInt (fun i j => M ((Perm.swap r₁ r₂).toFun i) j) = detInt M := by
    apply detInt_congr; intro i j
    dsimp only [Perm.swap]
    by_cases h1 : i = r₁
    · subst h1; simp [heq j]
    · by_cases h2 : i = r₂
      · subst h2; simp [h1, (heq j).symm]
      · simp [h1, h2]
  rw [hsame] at hsw
  omega

theorem detInt_row_linear {n : Nat} (r₀ : Fin n) (c : Int)
    (M A B : Fin n → Fin n → Int)
    (hrow : ∀ j, M r₀ j = A r₀ j + c * B r₀ j)
    (hotherA : ∀ i, i ≠ r₀ → ∀ j, M i j = A i j)
    (hotherB : ∀ i, i ≠ r₀ → ∀ j, M i j = B i j) :
    detInt M = detInt A + c * detInt B := by
  unfold detInt
  rw [← sumListInt_mul_left, ← sumListInt_add]
  apply sumListInt_congr; intro σ _
  rw [prodInt_factor r₀.isLt (fun i => if h : i < n then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1)]
  rw [prodInt_factor r₀.isLt (fun i => if h : i < n then A ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1)]
  rw [prodInt_factor r₀.isLt (fun i => if h : i < n then B ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1)]
  have hr₀ : (⟨r₀.val, r₀.isLt⟩ : Fin n) = r₀ := Fin.ext rfl
  simp only [r₀.isLt, ↓reduceDIte, hr₀, hrow]
  have hrestA : prodInt n (fun i => if i = r₀.val then 1 else if h : i < n then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1) =
      prodInt n (fun i => if i = r₀.val then 1 else if h : i < n then A ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1) := by
    apply prodInt_congr; intro i hi
    by_cases h : i = r₀.val
    · simp [h]
    · have hne : (⟨i, hi⟩ : Fin n) ≠ r₀ := fun heq => h (congrArg Fin.val heq)
      simp [h, hi, hotherA ⟨i, hi⟩ hne]
  have hrestB : prodInt n (fun i => if i = r₀.val then 1 else if h : i < n then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1) =
      prodInt n (fun i => if i = r₀.val then 1 else if h : i < n then B ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1) := by
    apply prodInt_congr; intro i hi
    by_cases h : i = r₀.val
    · simp [h]
    · have hne : (⟨i, hi⟩ : Fin n) ≠ r₀ := fun heq => h (congrArg Fin.val heq)
      simp [h, hi, hotherB ⟨i, hi⟩ hne]
  rw [hrestA]
  have hAB : prodInt n (fun i => if i = r₀.val then 1 else if h : i < n then A ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1) =
      prodInt n (fun i => if i = r₀.val then 1 else if h : i < n then B ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1) := by
    rw [← hrestA, hrestB]
  rw [hAB]
  generalize prodInt n (fun i => if i = r₀.val then 1 else if h : i < n then B ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1) = P
  rw [Int.add_mul, Int.mul_add]
  congr 1
  rw [Int.mul_assoc c, ← Int.mul_assoc (permSign σ), Int.mul_comm (permSign σ) c, Int.mul_assoc]

theorem detInt_rowAdd {n : Nat} (M : Fin n → Fin n → Int)
    {r₀ r₁ : Fin n} (hne : r₀ ≠ r₁) (c : Int) :
    detInt (fun i j => if i = r₀ then M r₀ j + c * M r₁ j else M i j) = detInt M := by
  let B : Fin n → Fin n → Int := fun i j => if i = r₀ then M r₁ j else M i j
  have hlin := detInt_row_linear r₀ c
    (fun i j => if i = r₀ then M r₀ j + c * M r₁ j else M i j) M B
    (fun j => by simp [B])
    (fun i hi j => by simp [hi])
    (fun i hi j => by simp [B, hi])
  have hB : detInt B = 0 := detInt_eq_zero_of_eq_rows B hne (fun j => by simp [B])
  rw [hlin, hB, Int.mul_zero, Int.add_zero]

def matMul {n : Nat} (A B : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => sumInt n (fun k => if hk : k < n then A i ⟨k, hk⟩ * B ⟨k, hk⟩ j else 0)

theorem detInt_unitLower_mul {n : Nat} (L M : Fin n → Fin n → Int)
    (hdiag : ∀ i : Fin n, L i i = 1)
    (hlow : ∀ i j : Fin n, i.val < j.val → L i j = 0) :
    detInt (matMul L M) = detInt M := by
  -- Define hybrid matrix H r: rows i < r come from M, rows i ≥ r come from matMul L M.
  let H : Nat → Fin n → Fin n → Int := fun r i j =>
    if i.val < r then M i j else matMul L M i j
  have hstep : ∀ r < n, detInt (H r) = detInt (H (r + 1)) := by
    intro r hr
    let rFin : Fin n := ⟨r, hr⟩
    -- Build intermediate matrix G t where row r has M r j + sum_{k < t} L r k * M k j
    let G : Nat → Fin n → Fin n → Int := fun t i j =>
      if i = rFin then M rFin j + sumInt t (fun k => if hk : k < n then L rFin ⟨k, hk⟩ * M ⟨k, hk⟩ j else 0)
      else H (r + 1) i j
    have hGt : ∀ t ≤ r, detInt (G t) = detInt (H (r + 1)) := by
      intro t ht
      induction t with
      | zero =>
        apply detInt_congr; intro i j
        dsimp only [G, sumInt]
        by_cases hi : i = rFin
        · subst hi; simp [H, rFin]
        · simp [hi]
      | succ t ih =>
        have ht_lt_r : t < r := by omega
        have ht_lt_n : t < n := by omega
        let tFin : Fin n := ⟨t, ht_lt_n⟩
        have hne : rFin ≠ tFin := fun h => by have := congrArg Fin.val h; dsimp [rFin, tFin] at this; omega
        have hrow_t : ∀ j, G t tFin j = M tFin j := by
          intro j
          dsimp only [G, H]
          have hne' : tFin ≠ rFin := Ne.symm hne
          simp [hne', tFin, show t < r + 1 by omega]
        have hGsucc : detInt (G (t + 1)) = detInt (G t) := by
          have heq : detInt (G (t + 1)) =
              detInt (fun i j => if i = rFin then G t rFin j + L rFin tFin * G t tFin j else G t i j) := by
            apply detInt_congr; intro i j
            by_cases hi : i = rFin
            · subst hi
              dsimp only [G, sumInt]
              simp only [↓reduceIte, ht_lt_n, ↓reduceDIte]
              have hr_t : (if tFin = rFin then M rFin j +
                  sumInt t (fun k => if hk : k < n then L rFin ⟨k, hk⟩ * M ⟨k, hk⟩ j else 0)
                else H (r + 1) tFin j) = M tFin j := hrow_t j
              rw [hr_t]
              dsimp only [tFin]
              omega
            · simp [G, hi]
          rw [heq, detInt_rowAdd (G t) hne (L rFin tFin)]
        rw [hGsucc, ih (by omega)]
    rw [← hGt r (Nat.le_refl r)]
    apply detInt_congr; intro i j
    dsimp only [G, H]
    by_cases hir : i = rFin
    · subst hir
      simp only [rFin, Nat.lt_irrefl, ↓reduceIte]
      unfold matMul
      -- Split sumInt n at r + 1, noting terms > r vanish by hlow, term r is 1 * M rFin j
      have hsplit : ∀ m ≤ n, r < m →
          sumInt m (fun k => if hk : k < n then L rFin ⟨k, hk⟩ * M ⟨k, hk⟩ j else 0) =
          M rFin j + sumInt r (fun k => if hk : k < n then L rFin ⟨k, hk⟩ * M ⟨k, hk⟩ j else 0) := by
        intro m hm hrm
        induction m with
        | zero => omega
        | succ m ihm =>
          simp only [sumInt]
          by_cases hrm' : m = r
          · subst hrm'
            simp only [hr, ↓reduceDIte]
            have hrf : (⟨m, hr⟩ : Fin n) = rFin := Fin.ext rfl
            rw [hrf, hdiag rFin, Int.one_mul, Int.add_comm]
          · have hlt : r < m := by omega
            have hm' : m < n := by omega
            rw [ihm (by omega) hlt]
            simp only [hm', ↓reduceDIte]
            rw [hlow rFin ⟨m, hm'⟩ (by dsimp [rFin]; omega), Int.zero_mul, Int.add_zero]
      exact hsplit n (Nat.le_refl n) hr
    · have hne_val : i.val ≠ r := fun h => hir (Fin.ext h)
      have hiff : (i.val < r) ↔ (i.val < r + 1) := by omega
      simp only [hir, ↓reduceIte]
      by_cases hlt : i.val < r
      · have hlt' : i.val < r + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ i.val < r + 1 := by omega
        simp [hlt, hlt']
  have hall : ∀ k ≤ n, detInt (H 0) = detInt (H k) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [ih (by omega), hstep k (by omega)]
  have h0 : detInt (matMul L M) = detInt (H 0) :=
    detInt_congr (fun i j => by simp [H])
  have hn : detInt (H n) = detInt M :=
    detInt_congr (fun i j => by simp [H, i.isLt])
  rw [h0, hall n (Nat.le_refl n), hn]

theorem detInt_mul_unitUpper {n : Nat} (M U : Fin n → Fin n → Int)
    (hdiag : ∀ i : Fin n, U i i = 1)
    (hup : ∀ i j : Fin n, j.val < i.val → U i j = 0) :
    detInt (matMul M U) = detInt M := by
  rw [← detInt_transpose (matMul M U), ← detInt_transpose M]
  have htr : detInt (fun i j => matMul M U j i) =
      detInt (matMul (fun i j => U j i) (fun i j => M j i)) := by
    apply detInt_congr; intro i j
    unfold matMul
    apply sumInt_congr; intro k _
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte, Int.mul_comm]
    · simp only [hk, ↓reduceDIte]
  rw [htr]
  exact detInt_unitLower_mul (fun i j => U j i) (fun i j => M j i) hdiag (fun i j hij => hup j i hij)

-- Finite pigeonhole & injection-implies-surjection on Fin n
theorem fin_pigeonhole : ∀ {m n : Nat}, n < m → ∀ f : Fin m → Fin n, ∃ x y : Fin m, x ≠ y ∧ f x = f y
  | 0, _, hlt, _ => by omega
  | m + 1, 0, _, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | m + 1, n + 1, hlt, f => by
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    by_cases hhit : ∃ x : Fin m, f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = f last
    · rcases hhit with ⟨x, hx⟩
      refine ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, last, ?_, hx⟩
      intro heq
      have := congrArg Fin.val heq
      dsimp [last] at this
      have := x.isLt; omega
    · -- All x < m avoid f last; shrink codomain from n+1 to n
      let g : Fin m → Fin n := fun x =>
        let y := f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
        if hy : y.val < (f last).val then ⟨y.val, by have := (f last).isLt; omega⟩
        else ⟨y.val - 1, by
          have hne : y ≠ f last := fun h => hhit ⟨x, h⟩
          have hne_v : y.val ≠ (f last).val := fun h => hne (Fin.ext h)
          have := y.isLt; omega⟩
      rcases fin_pigeonhole (by omega : n < m) g with ⟨x₁, x₂, hne, hgx⟩
      refine ⟨⟨x₁.val, Nat.lt_succ_of_lt x₁.isLt⟩, ⟨x₂.val, Nat.lt_succ_of_lt x₂.isLt⟩, ?_, ?_⟩
      · intro heq
        have hv := congrArg Fin.val heq; dsimp at hv
        exact hne (Fin.ext hv)
      · have hv := congrArg Fin.val hgx
        dsimp only [g] at hv
        have hne1 : (f ⟨x₁.val, Nat.lt_succ_of_lt x₁.isLt⟩).val ≠ (f last).val :=
          fun h => hhit ⟨x₁, Fin.ext h⟩
        have hne2 : (f ⟨x₂.val, Nat.lt_succ_of_lt x₂.isLt⟩).val ≠ (f last).val :=
          fun h => hhit ⟨x₂, Fin.ext h⟩
        apply Fin.ext
        split at hv <;> split at hv <;> dsimp at hv <;> omega

theorem fin_inj_surj {n : Nat} (f : Fin n → Fin n) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  intro y
  by_cases h : ∃ x, f x = y
  · exact h
  · exfalso
    -- Construct g : Fin (n + 1) → Fin n by sending n ↦ y and x < n ↦ f x
    let g : Fin (n + 1) → Fin n := fun i =>
      if hi : i.val < n then f ⟨i.val, hi⟩ else y
    rcases fin_pigeonhole (Nat.lt_succ_self n) g with ⟨a, b, hab, hgab⟩
    dsimp only [g] at hgab
    by_cases ha : a.val < n <;> by_cases hb : b.val < n
    · simp only [ha, hb, ↓reduceDIte] at hgab
      have := hinj _ _ hgab
      have hv := congrArg Fin.val this; dsimp at hv
      exact hab (Fin.ext hv)
    · simp only [ha, hb, ↓reduceDIte] at hgab
      exact h ⟨⟨a.val, ha⟩, hgab⟩
    · simp only [ha, hb, ↓reduceDIte] at hgab
      exact h ⟨⟨b.val, hb⟩, hgab.symm⟩
    · have := a.isLt; have := b.isLt
      exact hab (Fin.ext (by omega))

-- Support-restricted bijection lemma for sumListInt
theorem sumListInt_filter_eq {α : Type} (l : List α) (p : α → Bool) (f : α → Int)
    (hz : ∀ x ∈ l, p x = false → f x = 0) :
    sumListInt l f = sumListInt (l.filter p) f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListInt, List.filter]
    cases hp : p x
    · simp only [hz x (List.mem_cons_self ..) hp, Int.zero_add]
      exact ih (fun y hy hpy => hz y (List.mem_cons_of_mem x hy) hpy)
    · simp only [sumListInt]
      rw [ih (fun y hy hpy => hz y (List.mem_cons_of_mem x hy) hpy)]

theorem nodup_filter {α : Type} {l : List α} (p : α → Bool) (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨hnx, hxs⟩
    simp only [List.filter]
    cases p x
    · exact ih hxs
    · rw [List.nodup_cons]
      refine ⟨?_, ih hxs⟩
      intro hmem
      rw [List.mem_filter] at hmem
      exact hnx hmem.1

theorem sumListInt_bijection_support {α β : Type} [DecidableEq α] [DecidableEq β]
    (l₁ : List α) (l₂ : List β)
    (p₁ : α → Bool) (p₂ : β → Bool) (f : α → Int) (g : β → Int)
    (φ : α → β) (ψ : β → α)
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hz₁ : ∀ a ∈ l₁, p₁ a = false → f a = 0)
    (hz₂ : ∀ b ∈ l₂, p₂ b = false → g b = 0)
    (hφ : ∀ a ∈ l₁, p₁ a = true → φ a ∈ l₂ ∧ p₂ (φ a) = true ∧ ψ (φ a) = a)
    (hψ : ∀ b ∈ l₂, p₂ b = true → ψ b ∈ l₁ ∧ p₁ (ψ b) = true ∧ φ (ψ b) = b)
    (hval : ∀ a ∈ l₁, p₁ a = true → f a = g (φ a)) :
    sumListInt l₁ f = sumListInt l₂ g := by
  rw [sumListInt_filter_eq l₁ p₁ f hz₁, sumListInt_filter_eq l₂ p₂ g hz₂]
  apply sumListInt_bijection (l₁.filter p₁) (l₂.filter p₂) φ ψ
    (nodup_filter p₁ hnd₁) (nodup_filter p₂ hnd₂)
  · intro a ha
    rw [List.mem_filter] at ha
    rcases hφ a ha.1 ha.2 with ⟨hm, hp2, hinv⟩
    exact ⟨List.mem_filter.mpr ⟨hm, hp2⟩, hinv⟩
  · intro b hb
    rw [List.mem_filter] at hb
    rcases hψ b hb.1 hb.2 with ⟨hm, hp1, hinv⟩
    exact ⟨List.mem_filter.mpr ⟨hm, hp1⟩, hinv⟩
  · intro a ha
    rw [List.mem_filter] at ha
    exact hval a ha.1 ha.2

-- Product sum over cartesian product of lists
def listProd {α β : Type} (l₁ : List α) (l₂ : List β) : List (α × β) :=
  l₁.flatMap (fun a => l₂.map (fun b => (a, b)))

theorem mem_listProd {α β : Type} {l₁ : List α} {l₂ : List β} {a : α} {b : β} :
    (a, b) ∈ listProd l₁ l₂ ↔ a ∈ l₁ ∧ b ∈ l₂ := by
  unfold listProd
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a', ha', b', hb', heq⟩
    cases heq; exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem nodup_listProd {α β : Type} {l₁ : List α} {l₂ : List β}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) : (listProd l₁ l₂).Nodup := by
  induction l₁ with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h₁
    rcases h₁ with ⟨hnx, hxs⟩
    have ih' := ih hxs
    clear ih hxs
    unfold listProd
    simp only [List.flatMap_cons]
    have hmap : (l₂.map (fun b => (x, b))).Nodup := by
      clear ih' hnx
      induction l₂ with
      | nil => exact List.nodup_nil
      | cons y ys ihy =>
        rw [List.nodup_cons] at h₂
        rcases h₂ with ⟨hny, hys⟩
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ihy hys⟩
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨z, hz, heq⟩
        cases heq; exact hny hz
    have hdisj : ∀ p ∈ l₂.map (fun b => (x, b)), p ∉ listProd xs l₂ := by
      intro p hp hq
      rw [List.mem_map] at hp
      rcases hp with ⟨b, _, rfl⟩
      rw [mem_listProd] at hq
      exact hnx hq.1
    clear h₂ hnx
    revert hmap hdisj
    induction (l₂.map (fun b => (x, b))) with
    | nil => intro _ _; exact ih'
    | cons p ps ihp =>
      intro hmap hdisj
      rw [List.nodup_cons] at hmap
      rcases hmap with ⟨hnp, hps⟩
      simp only [List.cons_append, List.nodup_cons]
      refine ⟨?_, ihp hps (fun q hq => hdisj q (List.mem_cons_of_mem p hq))⟩
      intro hm
      rw [List.mem_append] at hm
      rcases hm with hm | hm
      · exact hnp hm
      · exact hdisj p (List.mem_cons_self ..) hm

theorem sumListInt_listProd {α β : Type} (l₁ : List α) (l₂ : List β) (F : α → Int) (G : β → Int) :
    sumListInt (listProd l₁ l₂) (fun p => F p.1 * G p.2) = sumListInt l₁ F * sumListInt l₂ G := by
  induction l₁ with
  | nil => simp [listProd, sumListInt]
  | cons x xs ih =>
    unfold listProd at *
    simp only [List.flatMap_cons, sumListInt_append, sumListInt, Int.add_mul]
    rw [ih]
    congr 1
    clear ih
    induction l₂ with
    | nil => simp [sumListInt]
    | cons y ys ihy =>
      rw [List.map_cons, sumListInt, sumListInt, Int.mul_add, ihy]

-- Zero-Block Formula 0: Leading 1-row/1-col block upper-triangular (for Shift-0 Toeplitz-Hankel!)
theorem detInt_leading_one {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Int)
    (h00 : M ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ = 1)
    (hcol0 : ∀ i : Fin n, M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ n⟩ = 0) :
    detInt M = detInt (fun i j : Fin n =>
      M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
  unfold detInt
  let p₁ : Perm (n + 1) → Bool := fun σ => decide ((σ.toFun ⟨0, Nat.zero_lt_succ n⟩).val = 0)
  let φ : Perm (n + 1) → Perm n := fun σ =>
    if h : (σ.toFun ⟨0, Nat.zero_lt_succ n⟩).val = 0 then
      { toFun := fun i =>
          let y := σ.toFun ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          ⟨y.val - 1, by
            have hy : y.val ≠ 0 := by
              intro hz
              have heq : y = σ.toFun ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (by omega)
              have := σ.toFun_inj heq
              have := congrArg Fin.val this; dsimp at this; omega
            have := y.isLt; omega⟩
        invFun := fun j =>
          let x := σ.invFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          ⟨x.val - 1, by
            have hx : x.val ≠ 0 := by
              intro hz
              have h0 : x = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hz
              have := congrArg σ.toFun h0
              rw [σ.right_inv] at this
              have hv := congrArg Fin.val this; dsimp only at hv; rw [h] at hv; omega
            have := x.isLt; omega⟩
        left_inv := fun i => by
          apply Fin.ext; dsimp
          have hy : (σ.toFun ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val ≠ 0 := by
            intro hz
            have heq : σ.toFun ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = σ.toFun ⟨0, Nat.zero_lt_succ n⟩ :=
              Fin.ext (by rw [hz, h])
            have := σ.toFun_inj heq; have := congrArg Fin.val this; dsimp at this; omega
          have hmk : (⟨(σ.toFun ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val - 1 + 1,
              by have := (σ.toFun ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).isLt; omega⟩ : Fin (n + 1)) =
              σ.toFun ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := Fin.ext (by dsimp; omega)
          rw [hmk, σ.left_inv]; dsimp
        right_inv := fun j => by
          apply Fin.ext; dsimp
          have hx : (σ.invFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val ≠ 0 := by
            intro hz
            have h0 : σ.invFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hz
            have := congrArg σ.toFun h0
            rw [σ.right_inv] at this
            have hv := congrArg Fin.val this; dsimp only at hv; rw [h] at hv; omega
          have hmk : (⟨(σ.invFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val - 1 + 1,
              by have := (σ.invFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).isLt; omega⟩ : Fin (n + 1)) =
              σ.invFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := Fin.ext (by dsimp; omega)
          rw [hmk, σ.right_inv]; dsimp }
    else Perm.id n
  let ψ : Perm n → Perm (n + 1) := fun τ =>
    { toFun := fun i =>
        if hi : i.val = 0 then ⟨0, Nat.zero_lt_succ n⟩
        else ⟨(τ.toFun ⟨i.val - 1, by have := i.isLt; omega⟩).val + 1,
          Nat.succ_lt_succ (τ.toFun ⟨i.val - 1, by have := i.isLt; omega⟩).isLt⟩
      invFun := fun j =>
        if hj : j.val = 0 then ⟨0, Nat.zero_lt_succ n⟩
        else ⟨(τ.invFun ⟨j.val - 1, by have := j.isLt; omega⟩).val + 1,
          Nat.succ_lt_succ (τ.invFun ⟨j.val - 1, by have := j.isLt; omega⟩).isLt⟩
      left_inv := fun i => by
        apply Fin.ext; by_cases hi : i.val = 0
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          have hne : (τ.toFun ⟨i.val - 1, by have := i.isLt; omega⟩).val + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          have hmk : (⟨(τ.toFun ⟨i.val - 1, by have := i.isLt; omega⟩).val + 1 - 1,
              by have := (τ.toFun ⟨i.val - 1, by have := i.isLt; omega⟩).isLt; omega⟩ : Fin n) =
              τ.toFun ⟨i.val - 1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp)
          rw [hmk, τ.left_inv]; dsimp; omega
      right_inv := fun j => by
        apply Fin.ext; by_cases hj : j.val = 0
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          have hne : (τ.invFun ⟨j.val - 1, by have := j.isLt; omega⟩).val + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          have hmk : (⟨(τ.invFun ⟨j.val - 1, by have := j.isLt; omega⟩).val + 1 - 1,
              by have := (τ.invFun ⟨j.val - 1, by have := j.isLt; omega⟩).isLt; omega⟩ : Fin n) =
              τ.invFun ⟨j.val - 1, by have := j.isLt; omega⟩ := Fin.ext (by dsimp)
          rw [hmk, τ.right_inv]; dsimp; omega }
  apply sumListInt_bijection_support (allPerms (n + 1)) (allPerms n) p₁ (fun _ => true) _ _ φ ψ
    (allPerms_nodup (n + 1)) (allPerms_nodup n)
  · -- If σ(0) ≠ 0, then σ⁻¹(0) > 0, so column 0 entry is 0!
    intro σ _ hp
    have hne0 : (σ.toFun ⟨0, Nat.zero_lt_succ n⟩).val ≠ 0 := by
      dsimp only [p₁] at hp; exact of_decide_eq_false hp
    let r := σ.invFun ⟨0, Nat.zero_lt_succ n⟩
    have hr0 : r.val ≠ 0 := by
      intro hz
      have h0 : r = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hz
      have := congrArg σ.toFun h0
      rw [σ.right_inv] at this
      have := congrArg Fin.val this; dsimp at this; exact hne0 this.symm
    have hzero : prodInt (n + 1) (fun i => if h : i < n + 1 then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1) = 0 := by
      apply prodInt_zero_of_exists r.val r.isLt
      simp only [r.isLt, ↓reduceDIte]
      have hrm : (⟨r.val, r.isLt⟩ : Fin (n + 1)) = r := Fin.ext rfl
      rw [hrm, σ.right_inv]
      have hrp : r = ⟨(r.val - 1) + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hrp]
      exact hcol0 ⟨r.val - 1, by have := r.isLt; omega⟩
    rw [hzero, Int.mul_zero]
  · intro _ _ h; cases h
  · intro σ _ hp
    have h0 : (σ.toFun ⟨0, Nat.zero_lt_succ n⟩).val = 0 := by
      dsimp only [p₁] at hp; exact of_decide_eq_true hp
    refine ⟨allPerms_complete (φ σ), rfl, ?_⟩
    apply Perm.ext; intro i; apply Fin.ext
    dsimp only [ψ, φ]
    simp only [h0, ↓reduceDIte]
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte]
      have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
      rw [hi0, h0]
    · simp only [hi, ↓reduceDIte]
      have hi1 : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
      rw [hi1]
      have hne : (σ.toFun i).val ≠ 0 := by
        intro hz
        have heq : σ.toFun i = σ.toFun ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (by omega)
        have := σ.toFun_inj heq
        exact hi (congrArg Fin.val this)
      omega
  · intro τ _ _
    refine ⟨allPerms_complete (ψ τ), by simp [p₁, ψ], ?_⟩
    apply Perm.ext; intro i; apply Fin.ext
    dsimp only [φ, ψ]
    simp only [↓reduceDIte]
    have hne : i.val + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    have hmk : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp)
    rw [hmk]; omega
  · intro σ _ hp
    have h0 : (σ.toFun ⟨0, Nat.zero_lt_succ n⟩).val = 0 := by
      dsimp only [p₁] at hp; exact of_decide_eq_true hp
    -- invCount σ = invCount (φ σ) since σ(0) = 0 has 0 inversions with j > 0
    have hinv : invCount σ = invCount (φ σ) := by
      unfold invCount
      -- Shift sumNat (n+1) to 0 + sumNat n (fun i => ... (i+1))
      have hshift : ∀ m (f : Nat → Nat), sumNat (m + 1) f = f 0 + sumNat m (fun i => f (i + 1)) := by
        intro m f; induction m with
        | zero => simp [sumNat]
        | succ m ih => rw [sumNat, ih, sumNat]; omega
      rw [hshift]
      have hrow0 : sumNat (n + 1) (fun j => invInd σ 0 j) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun j hj => by
          unfold invInd; simp only [Nat.zero_lt_succ, hj, and_self, ↓reduceDIte, h0]
          split <;> omega), sumNat_zero]
      rw [hrow0, Nat.zero_add]
      apply sumNat_congr; intro i hi
      rw [hshift]
      have hcol0' : invInd σ (i + 1) 0 = 0 := by
        unfold invInd; simp only [Nat.succ_lt_succ hi, Nat.zero_lt_succ, and_self, ↓reduceDIte]
        split <;> omega
      rw [hcol0', Nat.zero_add]
      apply sumNat_congr; intro j hj
      unfold invInd
      simp only [Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, hi, hj, and_self, ↓reduceDIte]
      dsimp only [φ]; simp only [h0, ↓reduceDIte]
      have hne_i : (σ.toFun ⟨i + 1, Nat.succ_lt_succ hi⟩).val ≠ 0 := by
        intro hz
        have := σ.toFun_inj (Fin.ext (by omega : (σ.toFun ⟨i + 1, Nat.succ_lt_succ hi⟩).val = (σ.toFun ⟨0, Nat.zero_lt_succ n⟩).val))
        have := congrArg Fin.val this; dsimp at this; omega
      have hne_j : (σ.toFun ⟨j + 1, Nat.succ_lt_succ hj⟩).val ≠ 0 := by
        intro hz
        have := σ.toFun_inj (Fin.ext (by omega : (σ.toFun ⟨j + 1, Nat.succ_lt_succ hj⟩).val = (σ.toFun ⟨0, Nat.zero_lt_succ n⟩).val))
        have := congrArg Fin.val this; dsimp at this; omega
      split <;> split <;> omega
    have hsign : permSign σ = permSign (φ σ) := by unfold permSign; rw [hinv]
    rw [hsign]; congr 1
    have hpshift : ∀ m (f : Nat → Int), prodInt (m + 1) f = f 0 * prodInt m (fun i => f (i + 1)) := by
      intro m f; induction m with
      | zero => simp [prodInt]
      | succ m ih => rw [prodInt, ih, prodInt, Int.mul_assoc]
    rw [hpshift]
    have hf0 : (if h : 0 < n + 1 then M ⟨0, h⟩ (σ.toFun ⟨0, h⟩) else 1) = 1 := by
      simp only [Nat.zero_lt_succ, ↓reduceDIte]
      have hs0 : σ.toFun ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
      rw [hs0, h00]
    rw [hf0, Int.one_mul]
    apply prodInt_congr; intro i hi
    simp only [Nat.succ_lt_succ hi, hi, ↓reduceDIte]
    dsimp only [φ]; simp only [h0, ↓reduceDIte]
    have hne_i : (σ.toFun ⟨i + 1, Nat.succ_lt_succ hi⟩).val ≠ 0 := by
      intro hz
      have := σ.toFun_inj (Fin.ext (by omega : (σ.toFun ⟨i + 1, Nat.succ_lt_succ hi⟩).val = (σ.toFun ⟨0, Nat.zero_lt_succ n⟩).val))
      have := congrArg Fin.val this; dsimp at this; omega
    have hmk : (⟨(σ.toFun ⟨i + 1, Nat.succ_lt_succ hi⟩).val - 1 + 1,
        by have := (σ.toFun ⟨i + 1, Nat.succ_lt_succ hi⟩).isLt; omega⟩ : Fin (n + 1)) =
        σ.toFun ⟨i + 1, Nat.succ_lt_succ hi⟩ := Fin.ext (by dsimp; omega)
    rw [hmk]

-- Helper: if σ : Perm (p + q) maps [0, p) into [0, p), then σ⁻¹ maps [0, p) into [0, p) and σ maps [p, p+q) into [p, p+q)
theorem perm_preserves_prefix {p q : Nat} (σ : Perm (p + q))
    (hpre : ∀ i : Fin p, (σ.toFun ⟨i.val, by omega⟩).val < p) :
    (∀ j : Fin p, (σ.invFun ⟨j.val, by omega⟩).val < p) ∧
    (∀ i : Fin q, p ≤ (σ.toFun ⟨p + i.val, by omega⟩).val) ∧
    (∀ j : Fin q, p ≤ (σ.invFun ⟨p + j.val, by omega⟩).val) := by
  let f : Fin p → Fin p := fun i => ⟨(σ.toFun ⟨i.val, by omega⟩).val, hpre i⟩
  have hfinj : ∀ x y : Fin p, f x = f y → x = y := by
    intro x y hxy
    have hv := congrArg Fin.val hxy; dsimp [f] at hv
    have heq : σ.toFun ⟨x.val, by omega⟩ = σ.toFun ⟨y.val, by omega⟩ := Fin.ext hv
    have := σ.toFun_inj heq
    have hv2 := congrArg Fin.val this; dsimp at hv2
    exact Fin.ext hv2
  have hfsurj := fin_inj_surj f hfinj
  have hinv_pre : ∀ j : Fin p, (σ.invFun ⟨j.val, by omega⟩).val < p := by
    intro j
    rcases hfsurj j with ⟨x, hx⟩
    have hv := congrArg Fin.val hx; dsimp [f] at hv
    have heq : σ.toFun ⟨x.val, by omega⟩ = ⟨j.val, by omega⟩ := Fin.ext hv
    have := congrArg σ.invFun heq
    rw [σ.left_inv] at this
    have hv2 := congrArg Fin.val this; dsimp at hv2
    omega
  have hto_suf : ∀ i : Fin q, p ≤ (σ.toFun ⟨p + i.val, by omega⟩).val := by
    intro i
    by_cases hlt : (σ.toFun ⟨p + i.val, by omega⟩).val < p
    · exfalso
      let y : Fin p := ⟨(σ.toFun ⟨p + i.val, by omega⟩).val, hlt⟩
      have h1 := hinv_pre y
      have hmk : (⟨y.val, by omega⟩ : Fin (p + q)) = σ.toFun ⟨p + i.val, by omega⟩ := Fin.ext rfl
      rw [hmk, σ.left_inv] at h1; dsimp at h1; omega
    · omega
  have hinv_suf : ∀ j : Fin q, p ≤ (σ.invFun ⟨p + j.val, by omega⟩).val := by
    intro j
    by_cases hlt : (σ.invFun ⟨p + j.val, by omega⟩).val < p
    · exfalso
      have h1 := hpre ⟨(σ.invFun ⟨p + j.val, by omega⟩).val, hlt⟩
      have hmk : (⟨(σ.invFun ⟨p + j.val, by omega⟩).val, by omega⟩ : Fin (p + q)) =
          σ.invFun ⟨p + j.val, by omega⟩ := Fin.ext rfl
      rw [hmk, σ.right_inv] at h1; dsimp at h1; omega
    · omega
  exact ⟨hinv_pre, hto_suf, hinv_suf⟩

-- Helper: sumNat split
theorem sumNat_split (p q : Nat) (f : Nat → Nat) :
    sumNat (p + q) f = sumNat p f + sumNat q (fun j => f (p + j)) := by
  induction q with
  | zero => simp [sumNat]
  | succ q ih =>
    rw [show p + (q + 1) = (p + q) + 1 by omega]
    simp only [sumNat, ih]; omega

-- Decidable check whether σ maps [0, p) into [0, p)
def isBlockPerm {p q : Nat} (σ : Perm (p + q)) : Bool :=
  (List.range p).all (fun i =>
    if h : i < p + q then decide ((σ.toFun ⟨i, h⟩).val < p) else true)

theorem isBlockPerm_iff {p q : Nat} (σ : Perm (p + q)) :
    isBlockPerm σ = true ↔ ∀ i : Fin p, (σ.toFun ⟨i.val, by omega⟩).val < p := by
  unfold isBlockPerm
  rw [List.all_eq_true]
  constructor
  · intro hall i
    have hmem : i.val ∈ List.range p := List.mem_range.mpr i.isLt
    have h := hall i.val hmem
    have hlt : i.val < p + q := by omega
    simp only [hlt, ↓reduceDIte] at h
    exact of_decide_eq_true h
  · intro h i hmem
    have hi : i < p := List.mem_range.mp hmem
    have hlt : i < p + q := by omega
    simp only [hlt, ↓reduceDIte]
    exact decide_eq_true (h ⟨i, hi⟩)

-- Zero-Block Formula 1: Block Lower-Triangular Matrix (top-right p × q block = 0)
theorem detInt_blockLowerTri {p q : Nat} (M : Fin (p + q) → Fin (p + q) → Int)
    (hzero : ∀ (i : Fin p) (j : Fin q), M ⟨i.val, by omega⟩ ⟨p + j.val, by omega⟩ = 0) :
    detInt M =
    detInt (fun i j : Fin p => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) *
    detInt (fun i j : Fin q => M ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩) := by
  unfold detInt
  rw [← sumListInt_listProd]
  let φ : Perm (p + q) → Perm p × Perm q := fun σ =>
    if h : isBlockPerm σ = true then
      let hpre := (isBlockPerm_iff σ).mp h
      let hrest := perm_preserves_prefix σ hpre
      ( { toFun := fun i => ⟨(σ.toFun ⟨i.val, by omega⟩).val, hpre i⟩
          invFun := fun j => ⟨(σ.invFun ⟨j.val, by omega⟩).val, hrest.1 j⟩
          left_inv := fun i => by
            apply Fin.ext; dsimp
            rw [σ.left_inv]
          right_inv := fun j => by
            apply Fin.ext; dsimp
            rw [σ.right_inv] },
        { toFun := fun i => ⟨(σ.toFun ⟨p + i.val, by omega⟩).val - p,
            by have := (σ.toFun ⟨p + i.val, by omega⟩).isLt; have := hrest.2.1 i; omega⟩
          invFun := fun j => ⟨(σ.invFun ⟨p + j.val, by omega⟩).val - p,
            by have := (σ.invFun ⟨p + j.val, by omega⟩).isLt; have := hrest.2.2 j; omega⟩
          left_inv := fun i => by
            apply Fin.ext; dsimp
            have hge := hrest.2.1 i
            have hmk : (⟨p + ((σ.toFun ⟨p + i.val, by omega⟩).val - p),
                by have := (σ.toFun ⟨p + i.val, by omega⟩).isLt; omega⟩ : Fin (p + q)) =
                σ.toFun ⟨p + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hmk, σ.left_inv]; dsimp; omega
          right_inv := fun j => by
            apply Fin.ext; dsimp
            have hge := hrest.2.2 j
            have hmk : (⟨p + ((σ.invFun ⟨p + j.val, by omega⟩).val - p),
                by have := (σ.invFun ⟨p + j.val, by omega⟩).isLt; omega⟩ : Fin (p + q)) =
                σ.invFun ⟨p + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hmk, σ.right_inv]; dsimp; omega } )
    else (Perm.id p, Perm.id q)
  let ψ : Perm p × Perm q → Perm (p + q) := fun pair =>
    let σ₁ := pair.1; let σ₂ := pair.2
    { toFun := fun i =>
        if hi : i.val < p then ⟨(σ₁.toFun ⟨i.val, hi⟩).val, by have := (σ₁.toFun ⟨i.val, hi⟩).isLt; omega⟩
        else ⟨p + (σ₂.toFun ⟨i.val - p, by have := i.isLt; omega⟩).val,
          by have := (σ₂.toFun ⟨i.val - p, by have := i.isLt; omega⟩).isLt; omega⟩
      invFun := fun j =>
        if hj : j.val < p then ⟨(σ₁.invFun ⟨j.val, hj⟩).val, by have := (σ₁.invFun ⟨j.val, hj⟩).isLt; omega⟩
        else ⟨p + (σ₂.invFun ⟨j.val - p, by have := j.isLt; omega⟩).val,
          by have := (σ₂.invFun ⟨j.val - p, by have := j.isLt; omega⟩).isLt; omega⟩
      left_inv := fun i => by
        apply Fin.ext
        by_cases hi : i.val < p
        · simp only [hi, ↓reduceDIte]
          have hlt : (σ₁.toFun ⟨i.val, hi⟩).val < p := (σ₁.toFun ⟨i.val, hi⟩).isLt
          simp only [hlt, ↓reduceDIte]
          have hmk : (⟨(σ₁.toFun ⟨i.val, hi⟩).val, hlt⟩ : Fin p) = σ₁.toFun ⟨i.val, hi⟩ := Fin.ext rfl
          rw [hmk, σ₁.left_inv]
        · simp only [hi, ↓reduceDIte]
          have hge : ¬ p + (σ₂.toFun ⟨i.val - p, by have := i.isLt; omega⟩).val < p := by omega
          simp only [hge, ↓reduceDIte]
          have hmk : (⟨p + (σ₂.toFun ⟨i.val - p, by have := i.isLt; omega⟩).val - p,
              by have := (σ₂.toFun ⟨i.val - p, by have := i.isLt; omega⟩).isLt; omega⟩ : Fin q) =
              σ₂.toFun ⟨i.val - p, by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hmk, σ₂.left_inv]; dsimp; omega
      right_inv := fun j => by
        apply Fin.ext
        by_cases hj : j.val < p
        · simp only [hj, ↓reduceDIte]
          have hlt : (σ₁.invFun ⟨j.val, hj⟩).val < p := (σ₁.invFun ⟨j.val, hj⟩).isLt
          simp only [hlt, ↓reduceDIte]
          have hmk : (⟨(σ₁.invFun ⟨j.val, hj⟩).val, hlt⟩ : Fin p) = σ₁.invFun ⟨j.val, hj⟩ := Fin.ext rfl
          rw [hmk, σ₁.right_inv]
        · simp only [hj, ↓reduceDIte]
          have hge : ¬ p + (σ₂.invFun ⟨j.val - p, by have := j.isLt; omega⟩).val < p := by omega
          simp only [hge, ↓reduceDIte]
          have hmk : (⟨p + (σ₂.invFun ⟨j.val - p, by have := j.isLt; omega⟩).val - p,
              by have := (σ₂.invFun ⟨j.val - p, by have := j.isLt; omega⟩).isLt; omega⟩ : Fin q) =
              σ₂.invFun ⟨j.val - p, by have := j.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hmk, σ₂.right_inv]; dsimp; omega }
  apply sumListInt_bijection_support (allPerms (p + q)) (listProd (allPerms p) (allPerms q))
    isBlockPerm (fun _ => true) _ _ φ ψ
    (allPerms_nodup (p + q)) (nodup_listProd (allPerms_nodup p) (allPerms_nodup q))
  · -- If isBlockPerm σ = false, some i < p has σ(i) ≥ p, so M(i, σ(i)) = 0!
    intro σ _ hp
    have hnot : ¬ ∀ i : Fin p, (σ.toFun ⟨i.val, by omega⟩).val < p := by
      intro hall; rw [(isBlockPerm_iff σ).mpr hall] at hp; cases hp
    have hex : ∃ i : Fin p, p ≤ (σ.toFun ⟨i.val, by omega⟩).val := by
      by_cases h : ∃ i : Fin p, p ≤ (σ.toFun ⟨i.val, by omega⟩).val
      · exact h
      · exfalso; apply hnot; intro i
        by_cases hlt : (σ.toFun ⟨i.val, by omega⟩).val < p
        · exact hlt
        · exact False.elim (h ⟨i, by omega⟩)
    rcases hex with ⟨i, hi⟩
    have hz : prodInt (p + q) (fun k => if hk : k < p + q then M ⟨k, hk⟩ (σ.toFun ⟨k, hk⟩) else 1) = 0 := by
      apply prodInt_zero_of_exists i.val (by omega)
      simp only [show i.val < p + q by omega, ↓reduceDIte]
      have hmk : σ.toFun ⟨i.val, by omega⟩ = ⟨p + ((σ.toFun ⟨i.val, by omega⟩).val - p),
          by have := (σ.toFun ⟨i.val, by omega⟩).isLt; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hmk]
      exact hzero i ⟨(σ.toFun ⟨i.val, by omega⟩).val - p, by have := (σ.toFun ⟨i.val, by omega⟩).isLt; omega⟩
    rw [hz, Int.mul_zero]
  · intro _ _ h; cases h
  · intro σ _ hp
    refine ⟨mem_listProd.mpr ⟨allPerms_complete (φ σ).1, allPerms_complete (φ σ).2⟩, rfl, ?_⟩
    have hpre := (isBlockPerm_iff σ).mp hp
    have hrest := perm_preserves_prefix σ hpre
    apply Perm.ext; intro i; apply Fin.ext
    dsimp only [ψ, φ]; simp only [hp, ↓reduceDIte]
    by_cases hi : i.val < p
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      have hmk : (⟨p + (i.val - p), by have := i.isLt; omega⟩ : Fin (p + q)) = i := Fin.ext (by dsimp; omega)
      have hge := hrest.2.1 ⟨i.val - p, by have := i.isLt; omega⟩
      rw [hmk] at hge ⊢; omega
  · intro pair _ _
    have hbp : isBlockPerm (ψ pair) = true := by
      rw [isBlockPerm_iff]; intro i
      dsimp only [ψ]; simp only [i.isLt, ↓reduceDIte]
      exact (pair.1.toFun i).isLt
    refine ⟨allPerms_complete (ψ pair), hbp, ?_⟩
    rcases pair with ⟨σ₁, σ₂⟩
    dsimp only [φ]; simp only [hbp, ↓reduceDIte]
    congr 1
    · apply Perm.ext; intro i; apply Fin.ext
      dsimp only [ψ]; simp only [i.isLt, ↓reduceDIte]
    · apply Perm.ext; intro i; apply Fin.ext
      dsimp only [ψ]
      have hge : ¬ p + i.val < p := by omega
      simp only [hge, ↓reduceDIte]
      have hmk : (⟨p + i.val - p, by omega⟩ : Fin q) = i := Fin.ext (by dsimp; omega)
      rw [hmk]; omega
  · intro σ _ hp
    have hpre := (isBlockPerm_iff σ).mp hp
    have hrest := perm_preserves_prefix σ hpre
    -- invCount σ = invCount (φ σ).1 + invCount (φ σ).2 (zero cross-inversions!)
    have hinv : invCount σ = invCount (φ σ).1 + invCount (φ σ).2 := by
      unfold invCount
      rw [sumNat_split p q]
      have hpart1 : sumNat p (fun i => sumNat (p + q) (fun j => invInd σ i j)) =
          sumNat p (fun i => sumNat p (fun j => invInd (φ σ).1 i j)) := by
        apply sumNat_congr; intro i hi
        rw [sumNat_split p q]
        have hcross : sumNat q (fun j => invInd σ i (p + j)) = 0 := by
          rw [sumNat_congr (g := fun _ => 0) (fun j hj => by
            unfold invInd
            simp only [show i < p + q by omega, show p + j < p + q by omega, and_self, ↓reduceDIte]
            have h1 := hpre ⟨i, hi⟩
            have h2 := hrest.2.1 ⟨j, hj⟩
            dsimp only at h1 h2
            split <;> omega), sumNat_zero]
        rw [hcross, Nat.add_zero]
        apply sumNat_congr; intro j hj
        unfold invInd
        simp only [show i < p + q by omega, show j < p + q by omega, hi, hj, and_self, ↓reduceDIte]
        dsimp only [φ]; simp only [hp, ↓reduceDIte]
      have hpart2 : sumNat q (fun i => sumNat (p + q) (fun j => invInd σ (p + i) j)) =
          sumNat q (fun i => sumNat q (fun j => invInd (φ σ).2 i j)) := by
        apply sumNat_congr; intro i hi
        rw [sumNat_split p q]
        have hzero2 : sumNat p (fun j => invInd σ (p + i) j) = 0 := by
          rw [sumNat_congr (g := fun _ => 0) (fun j hj => by
            unfold invInd
            simp only [show p + i < p + q by omega, show j < p + q by omega, and_self, ↓reduceDIte]
            split <;> omega), sumNat_zero]
        rw [hzero2, Nat.zero_add]
        apply sumNat_congr; intro j hj
        unfold invInd
        simp only [show p + i < p + q by omega, show p + j < p + q by omega, hi, hj, and_self, ↓reduceDIte]
        dsimp only [φ]; simp only [hp, ↓reduceDIte]
        have h1 := hrest.2.1 ⟨i, hi⟩
        have h2 := hrest.2.1 ⟨j, hj⟩
        dsimp only at h1 h2
        split <;> split <;> omega
      rw [hpart1, hpart2]
    have hsign : permSign σ = permSign (φ σ).1 * permSign (φ σ).2 := by
      unfold permSign; rw [hinv, powNegOne_add]
    have hprod : prodInt (p + q) (fun i => if h : i < p + q then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1) =
        prodInt p (fun i => if h : i < p then M ⟨i, by omega⟩ ⟨((φ σ).1.toFun ⟨i, h⟩).val, by omega⟩ else 1) *
        prodInt q (fun i => if h : i < q then M ⟨p + i, by omega⟩ ⟨p + ((φ σ).2.toFun ⟨i, h⟩).val, by omega⟩ else 1) := by
      rw [prodInt_split p q]
      congr 1
      · apply prodInt_congr; intro i hi
        simp only [show i < p + q by omega, hi, ↓reduceDIte]
        dsimp only [φ]; simp only [hp, ↓reduceDIte]
      · apply prodInt_congr; intro i hi
        simp only [show p + i < p + q by omega, hi, ↓reduceDIte]
        dsimp only [φ]; simp only [hp, ↓reduceDIte]
        congr 1
        apply Fin.ext; dsimp
        have hge := hrest.2.1 ⟨i, hi⟩; dsimp only at hge; omega
    rw [hsign, hprod]
    generalize permSign (φ σ).1 = s1
    generalize permSign (φ σ).2 = s2
    generalize prodInt p (fun i => if h : i < p then M ⟨i, by omega⟩ ⟨((φ σ).1.toFun ⟨i, h⟩).val, by omega⟩ else 1) = P1
    generalize prodInt q (fun i => if h : i < q then M ⟨p + i, by omega⟩ ⟨p + ((φ σ).2.toFun ⟨i, h⟩).val, by omega⟩ else 1) = P2
    rw [Int.mul_assoc, ← Int.mul_assoc s2 P1 P2, Int.mul_comm s2 P1, Int.mul_assoc P1 s2 P2, ← Int.mul_assoc]

-- Zero-Block Formula 2: Even Block Anti-Diagonal (bottom-right k × k block = 0)
theorem detInt_blockAntiDiag {k : Nat} (M : Fin (k + k) → Fin (k + k) → Int)
    (hzero : ∀ (i j : Fin k), M ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩ = 0) :
    detInt M = powNegOne k *
      detInt (fun i j : Fin k => M ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩) *
      detInt (fun i j : Fin k => M ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩) := by
  -- Swap row t with row k + t for t = 0, 1, ..., k - 1!
  let R : Nat → Fin (k + k) → Fin (k + k) → Int := fun t i j =>
    if h1 : i.val < t ∧ i.val < k then M ⟨k + i.val, by omega⟩ j
    else if h2 : k ≤ i.val ∧ i.val < k + t then M ⟨i.val - k, by omega⟩ j
    else M i j
  have hstep : ∀ t < k, detInt (R (t + 1)) = -detInt (R t) := by
    intro t ht
    let r₁ : Fin (k + k) := ⟨t, by omega⟩
    let r₂ : Fin (k + k) := ⟨k + t, by omega⟩
    have hne : r₁ ≠ r₂ := fun h => by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
    rw [← detInt_swap_rows (R t) hne]
    apply detInt_congr; intro i j
    dsimp only [R, Perm.swap]
    by_cases h1 : i = r₁
    · subst h1
      simp only [↓reduceIte, r₁, r₂]
      split
      · split
        · omega
        · split
          · omega
          · rfl
      · omega
    · by_cases h2 : i = r₂
      · subst h2
        simp only [h1, ↓reduceIte, r₁, r₂]
        split
        · omega
        · split
          · split
            · omega
            · split
              · omega
              · congr 1; apply Fin.ext; dsimp; omega
          · omega
      · have hiv1 : i.val ≠ t := fun h => h1 (Fin.ext h)
        have hiv2 : i.val ≠ k + t := fun h => h2 (Fin.ext h)
        simp only [h1, h2, ↓reduceIte]
        split
        · split
          · rfl
          · omega
        · split
          · split
            · omega
            · split
              · rfl
              · omega
          · split
            · omega
            · split
              · omega
              · rfl
  have hall : ∀ t ≤ k, detInt (R t) = powNegOne t * detInt M := by
    intro t ht
    induction t with
    | zero =>
      rw [powNegOne_zero, Int.one_mul]
      apply detInt_congr; intro i j
      dsimp only [R]
      split; · omega
      · split; · omega
        · rfl
    | succ t ih =>
      rw [hstep t (by omega), ih (by omega), powNegOne_add, powNegOne_one]
      rw [Int.mul_neg, Int.mul_one, ← Int.neg_mul]
  have hRk := hall k (Nat.le_refl k)
  have htri : detInt (R k) =
      detInt (fun i j : Fin k => M ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩) *
      detInt (fun i j : Fin k => M ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩) := by
    rw [detInt_blockLowerTri (R k)]
    · congr 1
      · apply detInt_congr; intro i j
        dsimp only [R]
        split
        · rfl
        · have := i.isLt; omega
      · apply detInt_congr; intro i j
        dsimp only [R]
        split
        · omega
        · split
          · congr 1; apply Fin.ext; dsimp; omega
          · have := i.isLt; omega
    · intro i j
      dsimp only [R]
      split
      · exact hzero i j
      · have := i.isLt; omega
  rw [htri] at hRk
  have hmul := congrArg (fun x => powNegOne k * x) hRk
  rw [← Int.mul_assoc (powNegOne k) (powNegOne k), powNegOne_mul_self, Int.one_mul] at hmul
  rw [← hmul, Int.mul_comm (detInt (fun i j : Fin k => M ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩)), Int.mul_assoc]

-- Zero-Block Formula 3: Odd Bordered Block Anti-Diagonal (1 + (k + k))
theorem detInt_borderedAntiDiag {k : Nat} (M : Fin ((k + k) + 1) → Fin ((k + k) + 1) → Int)
    (h00 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = 1)
    (hrow0 : ∀ j : Fin k, M ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ = 0)
    (hcol0 : ∀ i : Fin k, M ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ = 0)
    (htl : ∀ i j : Fin k, M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = 0)
    (hbr : ∀ i j : Fin k, M ⟨k + i.val + 1, by omega⟩ ⟨k + j.val + 1, by omega⟩ = 0) :
    detInt M = powNegOne k *
      detInt (fun i j : Fin k => M ⟨i.val + 1, by omega⟩ ⟨k + j.val + 1, by omega⟩) *
      detInt (fun i j : Fin k => M ⟨k + i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) := by
  -- Step 1: Every nonzero permutation σ in detInt M MUST satisfy σ(0) = 0, so column 0 below row 0 can be zeroed!
  let M' : Fin ((k + k) + 1) → Fin ((k + k) + 1) → Int := fun i j =>
    if i.val ≠ 0 ∧ j.val = 0 then 0 else M i j
  have heqM : detInt M = detInt M' := by
    unfold detInt
    apply sumListInt_congr; intro σ _
    by_cases h0 : (σ.toFun ⟨0, by omega⟩).val = 0
    · congr 1
      apply prodInt_congr; intro i hi
      simp only [hi, ↓reduceDIte]
      dsimp only [M']
      by_cases hi0 : i = 0
      · simp [hi0]
      · have hne : (σ.toFun ⟨i, hi⟩).val ≠ 0 := by
          intro hz
          have heq : σ.toFun ⟨i, hi⟩ = σ.toFun ⟨0, by omega⟩ := Fin.ext (by rw [hz, h0])
          have := σ.toFun_inj heq
          have hv := congrArg Fin.val this; dsimp at hv; exact hi0 hv
        simp [hi0, hne]
    · -- Both products are 0! Wait: if σ(0) ≠ 0, in M' row σ⁻¹(0) > 0 hits col 0 = 0; in M either some i∈[1..k] hits ≤ k or all [1..k] hit [k+1..2k] so σ(0) ∈ [1..k] hits row0 = 0!
      have hzM' : prodInt ((k + k) + 1) (fun i => if hi : i < (k + k) + 1 then M' ⟨i, hi⟩ (σ.toFun ⟨i, hi⟩) else 1) = 0 := by
        let r := σ.invFun ⟨0, by omega⟩
        have hr0 : r.val ≠ 0 := by
          intro hz
          have := congrArg σ.toFun (Fin.ext hz : r = ⟨0, by omega⟩)
          rw [σ.right_inv] at this
          have hv := congrArg Fin.val this; dsimp at hv; exact h0 hv.symm
        apply prodInt_zero_of_exists r.val r.isLt
        simp only [r.isLt, ↓reduceDIte]
        have hrm : (⟨r.val, r.isLt⟩ : Fin ((k + k) + 1)) = r := Fin.ext rfl
        rw [hrm, σ.right_inv]
        dsimp only [M']
        split; · rfl
        · exfalso; exact ‹¬ (r.val ≠ 0 ∧ (⟨0, by omega⟩ : Fin ((k + k) + 1)).val = 0)› ⟨hr0, rfl⟩
      have hzM : prodInt ((k + k) + 1) (fun i => if hi : i < (k + k) + 1 then M ⟨i, hi⟩ (σ.toFun ⟨i, hi⟩) else 1) = 0 := by
        by_cases hall : ∀ i : Fin k, k + 1 ≤ (σ.toFun ⟨i.val + 1, by omega⟩).val
        · -- Then [1..k] injects into [k+1..2k], so by fin_inj_surj it covers all [k+1..2k]!
          let f : Fin k → Fin k := fun i =>
            ⟨(σ.toFun ⟨i.val + 1, by omega⟩).val - (k + 1),
              by have := (σ.toFun ⟨i.val + 1, by omega⟩).isLt; have := hall i; omega⟩
          have hfinj : ∀ x y : Fin k, f x = f y → x = y := by
            intro x y hxy
            have hv := congrArg Fin.val hxy; dsimp [f] at hv
            have hx := hall x; have hy := hall y
            have heq : σ.toFun ⟨x.val + 1, by omega⟩ = σ.toFun ⟨y.val + 1, by omega⟩ := Fin.ext (by omega)
            have := σ.toFun_inj heq
            have hv2 := congrArg Fin.val this; dsimp at hv2
            exact Fin.ext (by omega)
          have hs0_le : (σ.toFun ⟨0, by omega⟩).val ≤ k := by
            by_cases hgt : k + 1 ≤ (σ.toFun ⟨0, by omega⟩).val
            · exfalso
              let y : Fin k := ⟨(σ.toFun ⟨0, by omega⟩).val - (k + 1),
                by have := (σ.toFun ⟨0, by omega⟩).isLt; omega⟩
              rcases fin_inj_surj f hfinj y with ⟨x, hx⟩
              have hv := congrArg Fin.val hx; dsimp only [f, y] at hv
              have hax := hall x
              have heq : σ.toFun ⟨x.val + 1, by omega⟩ = σ.toFun ⟨0, by omega⟩ := Fin.ext (by omega)
              have := σ.toFun_inj heq
              have hv2 := congrArg Fin.val this; dsimp at hv2; omega
            · omega
          apply prodInt_zero_of_exists 0 (by omega)
          simp only [show 0 < (k + k) + 1 by omega, ↓reduceDIte]
          have hmk : σ.toFun ⟨0, by omega⟩ = ⟨((σ.toFun ⟨0, by omega⟩).val - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hmk]
          exact hrow0 ⟨(σ.toFun ⟨0, by omega⟩).val - 1, by omega⟩
        · have hex : ∃ i : Fin k, (σ.toFun ⟨i.val + 1, by omega⟩).val ≤ k := by
            by_cases h : ∃ i : Fin k, (σ.toFun ⟨i.val + 1, by omega⟩).val ≤ k
            · exact h
            · exfalso; apply hall; intro i
              by_cases hle : (σ.toFun ⟨i.val + 1, by omega⟩).val ≤ k
              · exact False.elim (h ⟨i, hle⟩)
              · omega
          rcases hex with ⟨i, hi⟩
          apply prodInt_zero_of_exists (i.val + 1) (by omega)
          simp only [show i.val + 1 < (k + k) + 1 by omega, ↓reduceDIte]
          by_cases hz0 : (σ.toFun ⟨i.val + 1, by omega⟩).val = 0
          · have hmk : σ.toFun ⟨i.val + 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hz0
            rw [hmk]; exact hcol0 i
          · have hmk : σ.toFun ⟨i.val + 1, by omega⟩ =
                ⟨((σ.toFun ⟨i.val + 1, by omega⟩).val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hmk]; exact htl i ⟨(σ.toFun ⟨i.val + 1, by omega⟩).val - 1, by omega⟩
      rw [hzM, hzM']
  rw [heqM]
  rw [detInt_leading_one M'
    (by dsimp only [M']; split; · omega
        · exact h00)
    (fun i => by dsimp only [M']; split; · rfl
                 · omega)]
  rw [detInt_blockAntiDiag]
  · have hA : detInt (fun i j : Fin k => M' ⟨i.val + 1, by omega⟩ ⟨k + j.val + 1, by omega⟩) =
        detInt (fun i j : Fin k => M ⟨i.val + 1, by omega⟩ ⟨k + j.val + 1, by omega⟩) := by
      apply detInt_congr; intro i j; dsimp only [M']; split
      · omega
      · rfl
    have hB : detInt (fun i j : Fin k => M' ⟨k + i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) =
        detInt (fun i j : Fin k => M ⟨k + i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) := by
      apply detInt_congr; intro i j; dsimp only [M']; split
      · omega
      · rfl
    rw [hA, hB]
  · intro i j
    dsimp only [M']; split; · omega
    · exact hbr i j

-- Zero-Block Formula 4: Odd Rectangular Zero Block (M i j = 0 for all i ≤ k ∧ j ≤ k)
theorem detInt_odd_zeroBlock {k : Nat} (M : Fin (2 * k + 1) → Fin (2 * k + 1) → Int)
    (hzero : ∀ (i j : Fin (2 * k + 1)), i.val ≤ k → j.val ≤ k → M i j = 0) :
    detInt M = 0 := by
  unfold detInt
  rw [sumListInt_congr (g := fun _ => 0) (fun σ _ => by
    have hex : ∃ i : Fin (k + 1), (σ.toFun ⟨i.val, by omega⟩).val ≤ k := by
      by_cases h : ∃ i : Fin (k + 1), (σ.toFun ⟨i.val, by omega⟩).val ≤ k
      · exact h
      · exfalso
        have hgt : ∀ i : Fin (k + 1), k + 1 ≤ (σ.toFun ⟨i.val, by omega⟩).val := by
          intro i
          by_cases hle : (σ.toFun ⟨i.val, by omega⟩).val ≤ k
          · exact False.elim (h ⟨i, hle⟩)
          · omega
        let f : Fin (k + 1) → Fin k := fun i =>
          ⟨(σ.toFun ⟨i.val, by omega⟩).val - (k + 1),
            by have := (σ.toFun ⟨i.val, by omega⟩).isLt; have := hgt i; omega⟩
        rcases fin_pigeonhole (Nat.lt_succ_self k) f with ⟨x, y, hxy, hfxy⟩
        have hv := congrArg Fin.val hfxy; dsimp [f] at hv
        have hx := hgt x; have hy := hgt y
        have heq : σ.toFun ⟨x.val, by omega⟩ = σ.toFun ⟨y.val, by omega⟩ := Fin.ext (by omega)
        have := σ.toFun_inj heq
        have hv2 := congrArg Fin.val this; dsimp at hv2
        exact hxy (Fin.ext hv2)
    rcases hex with ⟨i, hi⟩
    have hz : prodInt (2 * k + 1) (fun r => if hr : r < 2 * k + 1 then M ⟨r, hr⟩ (σ.toFun ⟨r, hr⟩) else 1) = 0 := by
      apply prodInt_zero_of_exists i.val (by omega)
      simp only [show i.val < 2 * k + 1 by omega, ↓reduceDIte]
      exact hzero ⟨i.val, by omega⟩ (σ.toFun ⟨i.val, by omega⟩) (by dsimp; omega) hi
    rw [hz, Int.mul_zero]), sumListInt_zero]

-- ============================================================================
-- Section 5: Universal Toeplitz–Hankel Power-Series Inversion Over ℤ
-- ============================================================================

def hankelMat (a : Nat → Int) (s m : Nat) : Fin m → Fin m → Int :=
  fun i j => a (i.val + j.val + s)

def hankelDet (a : Nat → Int) (s m : Nat) : Int :=
  detInt (hankelMat a s m)

def toeplitzLower (g : Nat → Int) (m : Nat) : Fin m → Fin m → Int :=
  fun i j => if j.val ≤ i.val then g (i.val - j.val) else 0

def IsPowerSeriesInv (g f : Nat → Int) : Prop :=
  g 0 = 1 ∧ ∀ n : Nat, sumInt (n + 1) (fun r => g r * f (n - r)) = if n = 0 then 1 else 0

theorem isPowerSeriesInv_f0 {g f : Nat → Int} (h : IsPowerSeriesInv g f) : f 0 = 1 := by
  have h0 := h.2 0
  simp only [sumInt, Int.zero_add, Nat.sub_zero, ↓reduceIte, h.1, Int.one_mul] at h0
  exact h0

theorem sumInt_split (p q : Nat) (f : Nat → Int) :
    sumInt (p + q) f = sumInt p f + sumInt q (fun j => f (p + j)) := by
  induction q with
  | zero => simp [sumInt]
  | succ q ih =>
    rw [show p + (q + 1) = (p + q) + 1 by omega]
    simp only [sumInt, ih]; omega

theorem sumInt_rev (n : Nat) (f : Nat → Int) :
    sumInt n (fun k => f (n - 1 - k)) = sumInt n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hshift : ∀ m (h : Nat → Int), sumInt (m + 1) h = h 0 + sumInt m (fun k => h (k + 1)) := by
      intro m h; induction m with
      | zero => simp [sumInt]
      | succ m ihm => rw [sumInt, ihm, sumInt]; omega
    rw [hshift n (fun k => f (n + 1 - 1 - k))]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hrest : sumInt n (fun k => f (n - (k + 1))) = sumInt n (fun k => f (n - 1 - k)) := by
      apply sumInt_congr; intro k hk
      congr 1; omega
    rw [hrest, ih, sumInt, Int.add_comm]

theorem sumInt_neg (n : Nat) (f : Nat → Int) :
    sumInt n (fun k => -f k) = -sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih]; omega

-- Shift-1 Toeplitz-Hankel Inversion: H_m^(1)(f) = (-1)^m * H_m^(1)(g)
theorem hankelDet_shift1_inv {g f : Nat → Int} (hinv : IsPowerSeriesInv g f) (m : Nat) :
    hankelDet f 1 m = powNegOne m * hankelDet g 1 m := by
  have hf0 := isPowerSeriesInv_f0 hinv
  let L := toeplitzLower g m
  let U : Fin m → Fin m → Int := fun i j => toeplitzLower f m j i
  have hmat : matMul L (hankelMat f 1 m) =
      fun i j => -matMul (hankelMat g 1 m) U i j := by
    funext i j
    unfold matMul L U toeplitzLower hankelMat
    -- LHS = sum_{k ≤ i} g(i-k) f(k+j+1) = sum_{r=0}^i g(r) f(i+j+1-r)
    have hlhs : sumInt m (fun k => if hk : k < m then
        (if k ≤ i.val then g (i.val - k) else 0) * f (k + j.val + 1) else 0) =
        sumInt (i.val + 1) (fun r => g r * f (i.val + j.val + 1 - r)) := by
      have hsp := sumInt_split (i.val + 1) (m - (i.val + 1)) (fun k => if hk : k < m then
        (if k ≤ i.val then g (i.val - k) else 0) * f (k + j.val + 1) else 0)
      rw [show (i.val + 1) + (m - (i.val + 1)) = m by have := i.isLt; omega] at hsp
      rw [hsp]
      have htail : sumInt (m - (i.val + 1)) (fun t =>
          if hk : i.val + 1 + t < m then
            (if i.val + 1 + t ≤ i.val then g (i.val - (i.val + 1 + t)) else 0) * f (i.val + 1 + t + j.val + 1)
          else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => 0) (fun t _ => by
          by_cases hk : i.val + 1 + t < m
          · have hnot : ¬ i.val + 1 + t ≤ i.val := by omega
            simp [hk, hnot]
          · simp [hk]), sumInt_zero]
      rw [htail, Int.add_zero]
      rw [← sumInt_rev (i.val + 1) (fun r => g r * f (i.val + j.val + 1 - r))]
      apply sumInt_congr; intro k hk
      have hkm : k < m := by have := i.isLt; omega
      have hki : k ≤ i.val := by omega
      simp only [hkm, hki, ↓reduceDIte, ↓reduceIte]
      congr 1; congr 1; omega
    -- RHS = - sum_{s=0}^j g(i+1+s) f(j-s)
    have hrhs : sumInt m (fun k => if hk : k < m then
        g (i.val + k + 1) * (if k ≤ j.val then f (j.val - k) else 0) else 0) =
        sumInt (j.val + 1) (fun s => g (i.val + 1 + s) * f (j.val - s)) := by
      have hsp := sumInt_split (j.val + 1) (m - (j.val + 1)) (fun k => if hk : k < m then
        g (i.val + k + 1) * (if k ≤ j.val then f (j.val - k) else 0) else 0)
      rw [show (j.val + 1) + (m - (j.val + 1)) = m by have := j.isLt; omega] at hsp
      rw [hsp]
      have htail : sumInt (m - (j.val + 1)) (fun t =>
          if hk : j.val + 1 + t < m then
            g (i.val + (j.val + 1 + t) + 1) * (if j.val + 1 + t ≤ j.val then f (j.val - (j.val + 1 + t)) else 0)
          else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => 0) (fun t _ => by
          by_cases hk : j.val + 1 + t < m
          · have hnot : ¬ j.val + 1 + t ≤ j.val := by omega
            simp [hk, hnot]
          · simp [hk]), sumInt_zero]
      rw [htail, Int.add_zero]
      apply sumInt_congr; intro s hs
      have hsm : s < m := by have := j.isLt; omega
      have hsj : s ≤ j.val := by omega
      simp only [hsm, hsj, ↓reduceDIte, ↓reduceIte]
      congr 1; congr 1; omega
    rw [hlhs, hrhs]
    have htot := hinv.2 (i.val + j.val + 1)
    have hne0 : i.val + j.val + 1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at htot
    rw [show i.val + j.val + 1 + 1 = (i.val + 1) + (j.val + 1) by omega, sumInt_split] at htot
    have hrem : sumInt (j.val + 1) (fun s => g (i.val + 1 + s) * f (i.val + j.val + 1 - (i.val + 1 + s))) =
        sumInt (j.val + 1) (fun s => g (i.val + 1 + s) * f (j.val - s)) := by
      apply sumInt_congr; intro s _
      congr 1; congr 1; omega
    rw [hrem] at htot
    omega
  have h1 : detInt (matMul L (hankelMat f 1 m)) = hankelDet f 1 m :=
    detInt_unitLower_mul L (hankelMat f 1 m)
      (fun i => by simp [L, toeplitzLower, hinv.1])
      (fun i j hij => by
        have hnot : ¬ j.val ≤ i.val := by omega
        simp [L, toeplitzLower, hnot])
  have h2 : detInt (fun i j => -matMul (hankelMat g 1 m) U i j) =
      powNegOne m * hankelDet g 1 m := by
    rw [detInt_neg]
    congr 1
    exact detInt_mul_unitUpper (hankelMat g 1 m) U
      (fun i => by simp [U, toeplitzLower, hf0])
      (fun i j hij => by
        have hnot : ¬ i.val ≤ j.val := by omega
        simp [U, toeplitzLower, hnot])
  rw [← h1, hmat, h2]

-- Shift-0 Toeplitz-Hankel Inversion: H_{m+1}^(0)(f) = (-1)^m * H_m^(2)(g)
theorem hankelDet_shift0_inv {g f : Nat → Int} (hinv : IsPowerSeriesInv g f) (m : Nat) :
    hankelDet f 0 (m + 1) = powNegOne m * hankelDet g 2 m := by
  have hf0 := isPowerSeriesInv_f0 hinv
  let L := toeplitzLower g (m + 1)
  let B : Fin (m + 1) → Fin (m + 1) → Int := fun i j =>
    if i.val = 0 then (if j.val = 0 then 1 else -g j.val)
    else if j.val = 0 then 0
    else -g (i.val + j.val)
  let U : Fin (m + 1) → Fin (m + 1) → Int := fun i j =>
    if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if j.val = 0 then 0
    else if i.val ≤ j.val then f (j.val - i.val) else 0
  have hmat : matMul L (hankelMat f 0 (m + 1)) = matMul B U := by
    funext i j
    unfold matMul L B U toeplitzLower hankelMat
    -- LHS = sum_{r=0}^i g(r) f(i+j-r)
    have hlhs : sumInt (m + 1) (fun k => if hk : k < m + 1 then
        (if k ≤ i.val then g (i.val - k) else 0) * f (k + j.val + 0) else 0) =
        sumInt (i.val + 1) (fun r => g r * f (i.val + j.val - r)) := by
      have hsp := sumInt_split (i.val + 1) (m - i.val) (fun k => if hk : k < m + 1 then
        (if k ≤ i.val then g (i.val - k) else 0) * f (k + j.val + 0) else 0)
      rw [show (i.val + 1) + (m - i.val) = m + 1 by have := i.isLt; omega] at hsp
      rw [hsp]
      have htail : sumInt (m - i.val) (fun t =>
          if hk : i.val + 1 + t < m + 1 then
            (if i.val + 1 + t ≤ i.val then g (i.val - (i.val + 1 + t)) else 0) * f (i.val + 1 + t + j.val + 0)
          else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => 0) (fun t _ => by
          by_cases hk : i.val + 1 + t < m + 1
          · have hnot : ¬ i.val + 1 + t ≤ i.val := by omega
            simp [hk, hnot]
          · simp [hk]), sumInt_zero]
      rw [htail, Int.add_zero]
      rw [← sumInt_rev (i.val + 1) (fun r => g r * f (i.val + j.val - r))]
      apply sumInt_congr; intro k hk
      have hkm : k < m + 1 := by have := i.isLt; omega
      have hki : k ≤ i.val := by omega
      simp only [hkm, hki, ↓reduceDIte, ↓reduceIte]
      congr 1; congr 1; omega
    rw [hlhs]
    -- Evaluate RHS by splitting k = 0 and k = s + 1 (s < m)
    have hshift : ∀ q (h : Nat → Int), sumInt (q + 1) h = h 0 + sumInt q (fun s => h (s + 1)) := by
      intro q h; induction q with
      | zero => simp [sumInt]
      | succ q ih => rw [sumInt, ih, sumInt]; omega
    rw [hshift m]
    dsimp only
    by_cases hj0 : j.val = 0
    · -- j = 0: LHS = delta_{i,0}, RHS k=0 gives delta_{i,0}, k=s+1 gives 0
      have htail0 : sumInt m (fun s =>
          if hk : s + 1 < m + 1 then
            (if i.val = 0 then if s + 1 = 0 then 1 else -g (s + 1) else if s + 1 = 0 then 0 else -g (i.val + (s + 1))) *
            (if s + 1 = 0 then if j.val = 0 then 1 else 0 else if j.val = 0 then 0 else if s + 1 ≤ j.val then f (j.val - (s + 1)) else 0)
          else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => 0) (fun s hs => by
          simp [Nat.succ_lt_succ hs, hj0]), sumInt_zero]
      rw [htail0, Int.add_zero]
      simp only [Nat.zero_lt_succ, ↓reduceDIte, hj0, ↓reduceIte, Int.mul_one]
      have htot := hinv.2 i.val
      simp only [Nat.add_zero]
      exact htot
    · -- j ≥ 1: k=0 term is 0, k=s+1 gives - sum_{s=0}^{j-1} g(i+1+s) f(j-1-s)
      have hk0 : (if hk : 0 < m + 1 then
          (if i.val = 0 then if (0 : Nat) = 0 then 1 else -g 0 else if (0 : Nat) = 0 then 0 else -g (i.val + 0)) *
          (if (0 : Nat) = 0 then if j.val = 0 then 1 else 0 else if j.val = 0 then 0 else if 0 ≤ j.val then f (j.val - 0) else 0)
        else 0) = 0 := by simp [hj0]
      rw [hk0, Int.zero_add]
      have hrhs : sumInt m (fun s =>
          if hk : s + 1 < m + 1 then
            (if i.val = 0 then if s + 1 = 0 then 1 else -g (s + 1) else if s + 1 = 0 then 0 else -g (i.val + (s + 1))) *
            (if s + 1 = 0 then if j.val = 0 then 1 else 0 else if j.val = 0 then 0 else if s + 1 ≤ j.val then f (j.val - (s + 1)) else 0)
          else 0) = -sumInt j.val (fun s => g (i.val + 1 + s) * f (j.val - 1 - s)) := by
        have hsp := sumInt_split j.val (m - j.val) (fun s =>
          if hk : s + 1 < m + 1 then
            (if i.val = 0 then if s + 1 = 0 then 1 else -g (s + 1) else if s + 1 = 0 then 0 else -g (i.val + (s + 1))) *
            (if s + 1 = 0 then if j.val = 0 then 1 else 0 else if j.val = 0 then 0 else if s + 1 ≤ j.val then f (j.val - (s + 1)) else 0)
          else 0)
        rw [show j.val + (m - j.val) = m by have := j.isLt; omega] at hsp
        rw [hsp]
        have htail : sumInt (m - j.val) (fun t =>
            if hk : j.val + t + 1 < m + 1 then
              (if i.val = 0 then if j.val + t + 1 = 0 then 1 else -g (j.val + t + 1)
               else if j.val + t + 1 = 0 then 0 else -g (i.val + (j.val + t + 1))) *
              (if j.val + t + 1 = 0 then if j.val = 0 then 1 else 0
               else if j.val = 0 then 0
               else if j.val + t + 1 ≤ j.val then f (j.val - (j.val + t + 1)) else 0)
            else 0) = 0 := by
          rw [sumInt_congr (g := fun _ => 0) (fun t _ => by
            by_cases hk : j.val + t + 1 < m + 1
            · have hnot : ¬ j.val + t + 1 ≤ j.val := by omega
              simp [hk, hj0, hnot]
            · simp [hk]), sumInt_zero]
        rw [htail, Int.add_zero, ← sumInt_neg]
        apply sumInt_congr; intro s hs
        have hsm : s + 1 < m + 1 := by have := j.isLt; omega
        have hsj : s + 1 ≤ j.val := by omega
        simp only [hsm, hsj, hj0, Nat.succ_ne_zero, ↓reduceDIte, ↓reduceIte]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte, Int.neg_mul]
          congr 1; congr 1
          · congr 1; omega
          · congr 1; omega
        · simp only [hi0, ↓reduceIte, Int.neg_mul]
          congr 1; congr 1
          · congr 1; omega
          · congr 1; omega
      rw [hrhs]
      have htot := hinv.2 (i.val + j.val)
      have hne0 : i.val + j.val ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at htot
      rw [show i.val + j.val + 1 = (i.val + 1) + j.val by omega, sumInt_split] at htot
      have hrem : sumInt j.val (fun s => g (i.val + 1 + s) * f (i.val + j.val - (i.val + 1 + s))) =
          sumInt j.val (fun s => g (i.val + 1 + s) * f (j.val - 1 - s)) := by
        apply sumInt_congr; intro s _; congr 1; congr 1; omega
      rw [hrem] at htot
      omega
  have h1 : detInt (matMul L (hankelMat f 0 (m + 1))) = hankelDet f 0 (m + 1) :=
    detInt_unitLower_mul L (hankelMat f 0 (m + 1))
      (fun i => by simp [L, toeplitzLower, hinv.1])
      (fun i j hij => by
        have hnot : ¬ j.val ≤ i.val := by omega
        simp [L, toeplitzLower, hnot])
  have h2 : detInt (matMul B U) = detInt B :=
    detInt_mul_unitUpper B U
      (fun i => by
        dsimp only [U]
        by_cases hi : i.val = 0
        · simp [hi]
        · simp [hi, hf0])
      (fun i j hij => by
        dsimp only [U]
        have hi : i.val ≠ 0 := by omega
        by_cases hj : j.val = 0
        · simp [hi, hj]
        · have hnot : ¬ i.val ≤ j.val := by omega
          simp [hi, hj, hnot])
  have h3 : detInt B = powNegOne m * hankelDet g 2 m := by
    rw [detInt_leading_one B (by simp [B]) (fun i => by simp [B])]
    have heq : detInt (fun i j : Fin m =>
        B ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
        detInt (fun i j : Fin m => -hankelMat g 2 m i j) := by
      apply detInt_congr; intro i j
      simp only [B, hankelMat, Nat.succ_ne_zero, ↓reduceIte]
      congr 1; congr 1; omega
    rw [heq, detInt_neg]
    rfl
  rw [← h1, hmat, h2, h3]

-- ============================================================================
-- Section 6: Exact Self-Similar Evaluation of H_m^(0)(r), H_m^(1)(r), H_m^(2)(r)
-- ============================================================================

-- Explicit constructive formal power-series inverse for any g with g 0 = 1
def seriesInv (g : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => -sumInt (n + 1) (fun s => g (s + 1) * seriesInv g (n - s))
termination_by n => n
decreasing_by omega

theorem seriesInv_zero (g : Nat → Int) : seriesInv g 0 = 1 := by
  rw [seriesInv]

theorem seriesInv_succ (g : Nat → Int) (n : Nat) :
    seriesInv g (n + 1) = -sumInt (n + 1) (fun s => g (s + 1) * seriesInv g (n - s)) := by
  rw [seriesInv]

theorem seriesInv_isPowerSeriesInv (g : Nat → Int) (hg0 : g 0 = 1) :
    IsPowerSeriesInv g (seriesInv g) := by
  refine ⟨hg0, fun n => ?_⟩
  cases n with
  | zero =>
    simp only [sumInt, Int.zero_add, Nat.sub_zero, ↓reduceIte, hg0, seriesInv_zero, Int.mul_one]
  | succ n =>
    have hshift : ∀ q (h : Nat → Int), sumInt (q + 1) h = h 0 + sumInt q (fun s => h (s + 1)) := by
      intro q h; induction q with
      | zero => simp [sumInt]
      | succ q ih => rw [sumInt, ih, sumInt]; omega
    rw [hshift (n + 1)]
    simp only [Nat.sub_zero, hg0, Int.one_mul, Nat.succ_ne_zero, ↓reduceIte]
    have hsub : sumInt (n + 1) (fun s => g (s + 1) * seriesInv g (n + 1 - (s + 1))) =
        sumInt (n + 1) (fun s => g (s + 1) * seriesInv g (n - s)) := by
      apply sumInt_congr; intro s _; congr 1; congr 1; omega
    rw [hsub, seriesInv_succ]
    omega

-- Rueppel sequence: r_n = 1 iff ∃ k, n = 2^k - 1
def rueppelBool : Nat → Bool
  | 0 => true
  | n + 1 => if (n + 1) % 2 = 0 then false else rueppelBool ((n + 1) / 2)
termination_by n => n
decreasing_by omega

def rueppel (n : Nat) : Int :=
  if rueppelBool n then 1 else 0

theorem rueppelBool_zero : rueppelBool 0 = true := by rw [rueppelBool]

theorem rueppelBool_two_mul_succ (u : Nat) : rueppelBool (2 * u + 2) = false := by
  rw [show 2 * u + 2 = (2 * u + 1) + 1 by omega, rueppelBool]
  have hmod : (2 * u + 1 + 1) % 2 = 0 := by omega
  simp only [hmod, ↓reduceIte]

theorem rueppelBool_two_mul_add_one (u : Nat) : rueppelBool (2 * u + 1) = rueppelBool u := by
  rw [rueppelBool]
  have hmod : ¬ (2 * u + 1) % 2 = 0 := by omega
  have hdiv : (2 * u + 1) / 2 = u := by omega
  simp only [hmod, ↓reduceIte, hdiv]

theorem rueppel_zero : rueppel 0 = 1 := by
  unfold rueppel; rw [rueppelBool_zero]; rfl

theorem rueppel_two_mul_succ (u : Nat) : rueppel (2 * u + 2) = 0 := by
  unfold rueppel; rw [rueppelBool_two_mul_succ]; rfl

theorem rueppel_two_mul_of_pos {u : Nat} (hu : 0 < u) : rueppel (2 * u) = 0 := by
  have : 2 * u = 2 * (u - 1) + 2 := by omega
  rw [this, rueppel_two_mul_succ]

theorem rueppel_two_mul_add_one (u : Nat) : rueppel (2 * u + 1) = rueppel u := by
  unfold rueppel; rw [rueppelBool_two_mul_add_one]

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

theorem rueppelBool_iff_pow2 (n : Nat) :
    rueppelBool n = true ↔ ∃ k : Nat, n = 2 ^ k - 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      constructor
      · intro _; exact ⟨0, rfl⟩
      · intro _; exact rueppelBool_zero
    | succ m =>
      by_cases hev : (m + 1) % 2 = 0
      · have hpos : 0 < (m + 1) / 2 := by omega
        have heq : m + 1 = 2 * ((m + 1) / 2 - 1) + 2 := by omega
        rw [heq, rueppelBool_two_mul_succ]
        constructor
        · intro h; cases h
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k =>
            have hpow := pow2_pos k
            rw [Nat.pow_succ] at hk
            omega
      · let u := (m + 1) / 2
        have heq : m + 1 = 2 * u + 1 := by omega
        rw [heq, rueppelBool_two_mul_add_one, ih u (by omega)]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          have hpow := pow2_pos k
          rw [Nat.pow_succ]; omega
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k =>
            refine ⟨k, ?_⟩
            have hpow := pow2_pos k
            rw [Nat.pow_succ] at hk
            omega

theorem rueppel_eq_one_iff (n : Nat) : rueppel n = 1 ↔ ∃ k : Nat, n = 2 ^ k - 1 := by
  unfold rueppel
  cases h : rueppelBool n
  · constructor
    · intro h1; cases h1
    · intro hex; have := (rueppelBool_iff_pow2 n).mpr hex; rw [h] at this; cases this
  · constructor
    · intro _; exact (rueppelBool_iff_pow2 n).mp h
    · intro _; rfl

theorem rueppel_eq_zero_iff (n : Nat) : rueppel n = 0 ↔ ¬ ∃ k : Nat, n = 2 ^ k - 1 := by
  unfold rueppel
  cases h : rueppelBool n
  · constructor
    · intro _ hex; have := (rueppelBool_iff_pow2 n).mpr hex; rw [h] at this; cases this
    · intro _; rfl
  · constructor
    · intro h0; cases h0
    · intro hnex; exfalso; exact hnex ((rueppelBool_iff_pow2 n).mp h)

-- Number of maximal runs of 1s in the binary representation of n, and OEIS A268411(n) = runsOfOnes n % 2
def runsOfOnes : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then runsOfOnes ((n + 1) / 2)
    else runsOfOnes ((n + 1) / 2) + if ((n + 1) / 2) % 2 = 0 then 1 else 0
termination_by n => n
decreasing_by all_goals omega

def a268411 (n : Nat) : Nat :=
  runsOfOnes n % 2

theorem runsOfOnes_zero : runsOfOnes 0 = 0 := by rw [runsOfOnes]

theorem runsOfOnes_two_mul (q : Nat) : runsOfOnes (2 * q) = runsOfOnes q := by
  cases q with
  | zero => simp [runsOfOnes_zero]
  | succ q =>
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, runsOfOnes]
    have hmod : (2 * q + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    simp only [hmod, ↓reduceIte, hdiv]

theorem runsOfOnes_two_mul_add_one (q : Nat) :
    runsOfOnes (2 * q + 1) = runsOfOnes q + if q % 2 = 0 then 1 else 0 := by
  rw [runsOfOnes]
  have hmod : ¬ (2 * q + 1) % 2 = 0 := by omega
  have hdiv : (2 * q + 1) / 2 = q := by omega
  simp only [hmod, ↓reduceIte, hdiv]

private theorem mul_two_div_two (a b : Nat) : (2 * a) * b / 2 = a * b := by
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]

private theorem mul_two_right_div_two (a b : Nat) : a * (2 * b) / 2 = a * b := by
  rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]

-- Mod-2 parity identity driving the exact closed form of H_m^(1)(r)
theorem rueppel_H1_parity (m : Nat) :
    (((m + 1) / 2) / 2 + (m / 2) * (m / 2 + 1) / 2 + runsOfOnes (m / 2)) % 2 =
    (m * (m + 1) / 2 + runsOfOnes m) % 2 := by
  let k := m / 4
  have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hr with h0 | h1 | h2 | h3
  · have hm : m = 4 * k := by omega
    rw [hm]
    have h1a : (4 * k + 1) / 2 / 2 = k := by omega
    have h1b : (4 * k) / 2 = 2 * k := by omega
    have hruns : runsOfOnes (4 * k) = runsOfOnes (2 * k) := by
      rw [show 4 * k = 2 * (2 * k) by omega, runsOfOnes_two_mul]
    rw [h1a, h1b, hruns]
    have ht1 : (2 * k) * (2 * k + 1) / 2 = k * (2 * k + 1) := mul_two_div_two k (2 * k + 1)
    have ht2 : (4 * k) * (4 * k + 1) / 2 = (2 * k) * (4 * k + 1) := by
      rw [show 4 * k = 2 * (2 * k) by omega, mul_two_div_two]
    rw [ht1, ht2]
    have hpar1 : (k * (2 * k + 1)) % 2 = k % 2 := by
      rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
    have hpar2 : ((2 * k) * (4 * k + 1)) % 2 = 0 := by
      rw [Nat.mul_mod, show (2 * k) % 2 = 0 by omega]; simp
    omega
  · have hm : m = 4 * k + 1 := by omega
    rw [hm]
    have h1a : (4 * k + 1 + 1) / 2 / 2 = k := by omega
    have h1b : (4 * k + 1) / 2 = 2 * k := by omega
    have hruns : runsOfOnes (4 * k + 1) = runsOfOnes (2 * k) + 1 := by
      rw [show 4 * k + 1 = 2 * (2 * k) + 1 by omega, runsOfOnes_two_mul_add_one]
      have hev : (2 * k) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
    rw [h1a, h1b, hruns]
    have ht1 : (2 * k) * (2 * k + 1) / 2 = k * (2 * k + 1) := mul_two_div_two k (2 * k + 1)
    have ht2 : (4 * k + 1) * (4 * k + 1 + 1) / 2 = (4 * k + 1) * (2 * k + 1) := by
      rw [show 4 * k + 1 + 1 = 2 * (2 * k + 1) by omega, mul_two_right_div_two]
    rw [ht1, ht2]
    have hpar1 : (k * (2 * k + 1)) % 2 = k % 2 := by
      rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
    have hpar2 : ((4 * k + 1) * (2 * k + 1)) % 2 = 1 := by
      rw [Nat.mul_mod, show (4 * k + 1) % 2 = 1 by omega, show (2 * k + 1) % 2 = 1 by omega]
    omega
  · have hm : m = 4 * k + 2 := by omega
    rw [hm]
    have h1a : (4 * k + 2 + 1) / 2 / 2 = k := by omega
    have h1b : (4 * k + 2) / 2 = 2 * k + 1 := by omega
    have hruns : runsOfOnes (4 * k + 2) = runsOfOnes (2 * k + 1) := by
      rw [show 4 * k + 2 = 2 * (2 * k + 1) by omega, runsOfOnes_two_mul]
    rw [h1a, h1b, hruns]
    have ht1 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, mul_two_right_div_two]
    have ht2 : (4 * k + 2) * (4 * k + 2 + 1) / 2 = (2 * k + 1) * (4 * k + 3) := by
      rw [show 4 * k + 2 = 2 * (2 * k + 1) by omega, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega,
        mul_two_div_two]
    rw [ht1, ht2]
    have hpar1 : ((2 * k + 1) * (k + 1)) % 2 = (k + 1) % 2 := by
      rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod]
    have hpar2 : ((2 * k + 1) * (4 * k + 3)) % 2 = 1 := by
      rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, show (4 * k + 3) % 2 = 1 by omega]
    omega
  · have hm : m = 4 * k + 3 := by omega
    rw [hm]
    have h1a : (4 * k + 3 + 1) / 2 / 2 = k + 1 := by omega
    have h1b : (4 * k + 3) / 2 = 2 * k + 1 := by omega
    have hruns : runsOfOnes (4 * k + 3) = runsOfOnes (2 * k + 1) := by
      rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by omega, runsOfOnes_two_mul_add_one]
      have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
      simp only [hodd, ↓reduceIte, Nat.add_zero]
    rw [h1a, h1b, hruns]
    have ht1 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, mul_two_right_div_two]
    have ht2 : (4 * k + 3) * (4 * k + 3 + 1) / 2 = (4 * k + 3) * (2 * k + 2) := by
      rw [show 4 * k + 3 + 1 = 2 * (2 * k + 2) by omega, mul_two_right_div_two]
    rw [ht1, ht2]
    have hpar1 : ((2 * k + 1) * (k + 1)) % 2 = (k + 1) % 2 := by
      rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod]
    have hpar2 : ((4 * k + 3) * (2 * k + 2)) % 2 = 0 := by
      rw [Nat.mul_mod, show (2 * k + 2) % 2 = 0 by omega]; simp
    omega

-- Even-first / odd-second permutation of Fin (p + q) when q ≤ p ∧ p ≤ q + 1
def evenOddPerm (p q : Nat) (hq : q ≤ p) (hp : p ≤ q + 1) : Perm (p + q) where
  toFun i :=
    if hi : i.val < p then ⟨2 * i.val, by omega⟩
    else ⟨2 * (i.val - p) + 1, by have := i.isLt; omega⟩
  invFun j :=
    if hj : j.val % 2 = 0 then ⟨j.val / 2, by have := j.isLt; omega⟩
    else ⟨p + j.val / 2, by have := j.isLt; omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases hi : i.val < p
    · simp only [hi, ↓reduceDIte]
      have hev : (2 * i.val) % 2 = 0 := by omega
      simp only [hev, ↓reduceDIte]; omega
    · simp only [hi, ↓reduceDIte]
      have hodd : ¬ (2 * (i.val - p) + 1) % 2 = 0 := by omega
      simp only [hodd, ↓reduceDIte]; omega
  right_inv j := by
    apply Fin.ext
    by_cases hj : j.val % 2 = 0
    · simp only [hj, ↓reduceDIte]
      have hlt : j.val / 2 < p := by have := j.isLt; omega
      simp only [hlt, ↓reduceDIte]; omega
    · simp only [hj, ↓reduceDIte]
      have hge : ¬ p + j.val / 2 < p := by omega
      simp only [hge, ↓reduceDIte]; omega

-- Even-first / odd-second permutation of Fin ((k + k) + 1) matching detInt_borderedAntiDiag:
-- 0 ↦ 0;  1..k ↦ 2, 4, ..., 2k;  k+1..2k ↦ 1, 3, ..., 2k-1
def evenOddPermOdd (k : Nat) : Perm ((k + k) + 1) where
  toFun i :=
    if hi : i.val ≤ k then ⟨2 * i.val, by omega⟩
    else ⟨2 * (i.val - (k + 1)) + 1, by have := i.isLt; omega⟩
  invFun j :=
    if hj : j.val % 2 = 0 then ⟨j.val / 2, by have := j.isLt; omega⟩
    else ⟨k + 1 + j.val / 2, by have := j.isLt; omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases hi : i.val ≤ k
    · simp only [hi, ↓reduceDIte]
      have hev : (2 * i.val) % 2 = 0 := by omega
      simp only [hev, ↓reduceDIte]; omega
    · simp only [hi, ↓reduceDIte]
      have hodd : ¬ (2 * (i.val - (k + 1)) + 1) % 2 = 0 := by omega
      simp only [hodd, ↓reduceDIte]; omega
  right_inv j := by
    apply Fin.ext
    by_cases hj : j.val % 2 = 0
    · simp only [hj, ↓reduceDIte]
      have hle : j.val / 2 ≤ k := by have := j.isLt; omega
      simp only [hle, ↓reduceDIte]; omega
    · simp only [hj, ↓reduceDIte]
      have hgt : ¬ k + 1 + j.val / 2 ≤ k := by omega
      simp only [hgt, ↓reduceDIte]; omega

-- Five exact self-similar block recurrences for Rueppel Hankel determinants over ℤ

theorem rueppel_H0_even (k : Nat) :
    hankelDet rueppel 0 (k + k) =
    powNegOne k * hankelDet rueppel 0 k * hankelDet rueppel 0 k := by
  unfold hankelDet
  rw [← detInt_conj (hankelMat rueppel 0 (k + k)) (evenOddPerm k k (Nat.le_refl k) (by omega))]
  rw [detInt_blockAntiDiag]
  · have hA : detInt (fun i j : Fin k =>
        hankelMat rueppel 0 (k + k)
          ((evenOddPerm k k (Nat.le_refl k) (by omega)).toFun ⟨i.val, by omega⟩)
          ((evenOddPerm k k (Nat.le_refl k) (by omega)).toFun ⟨k + j.val, by omega⟩)) =
        detInt (hankelMat rueppel 0 k) := by
      apply detInt_congr; intro i j
      simp only [hankelMat, evenOddPerm, i.isLt, show ¬ k + j.val < k by omega, ↓reduceDIte]
      rw [show 2 * i.val + (2 * (k + j.val - k) + 1) + 0 = 2 * (i.val + j.val) + 1 by omega,
        rueppel_two_mul_add_one]
      rfl
    have hB : detInt (fun i j : Fin k =>
        hankelMat rueppel 0 (k + k)
          ((evenOddPerm k k (Nat.le_refl k) (by omega)).toFun ⟨k + i.val, by omega⟩)
          ((evenOddPerm k k (Nat.le_refl k) (by omega)).toFun ⟨j.val, by omega⟩)) =
        detInt (hankelMat rueppel 0 k) := by
      apply detInt_congr; intro i j
      simp only [hankelMat, evenOddPerm, j.isLt, show ¬ k + i.val < k by omega, ↓reduceDIte]
      rw [show 2 * (k + i.val - k) + 1 + 2 * j.val + 0 = 2 * (i.val + j.val) + 1 by omega,
        rueppel_two_mul_add_one]
      rfl
    rw [hA, hB]
  · intro i j
    simp only [hankelMat, evenOddPerm, show ¬ k + i.val < k by omega, show ¬ k + j.val < k by omega, ↓reduceDIte]
    rw [show 2 * (k + i.val - k) + 1 + (2 * (k + j.val - k) + 1) + 0 = 2 * (i.val + j.val) + 2 by omega]
    exact rueppel_two_mul_succ (i.val + j.val)

theorem rueppel_H0_odd (k : Nat) :
    hankelDet rueppel 0 ((k + k) + 1) =
    powNegOne k * hankelDet rueppel 1 k * hankelDet rueppel 1 k := by
  unfold hankelDet
  rw [← detInt_conj (hankelMat rueppel 0 ((k + k) + 1)) (evenOddPermOdd k)]
  rw [detInt_borderedAntiDiag]
  · have hA : detInt (fun i j : Fin k =>
        hankelMat rueppel 0 ((k + k) + 1)
          ((evenOddPermOdd k).toFun ⟨i.val + 1, by omega⟩)
          ((evenOddPermOdd k).toFun ⟨k + j.val + 1, by omega⟩)) =
        detInt (hankelMat rueppel 1 k) := by
      apply detInt_congr; intro i j
      have hi : i.val + 1 ≤ k := by have := i.isLt; omega
      have hj : ¬ k + j.val + 1 ≤ k := by omega
      simp only [hankelMat, evenOddPermOdd, hi, hj, ↓reduceDIte]
      rw [show 2 * (i.val + 1) + (2 * (k + j.val + 1 - (k + 1)) + 1) + 0 = 2 * (i.val + j.val + 1) + 1 by omega,
        rueppel_two_mul_add_one]
    have hB : detInt (fun i j : Fin k =>
        hankelMat rueppel 0 ((k + k) + 1)
          ((evenOddPermOdd k).toFun ⟨k + i.val + 1, by omega⟩)
          ((evenOddPermOdd k).toFun ⟨j.val + 1, by omega⟩)) =
        detInt (hankelMat rueppel 1 k) := by
      apply detInt_congr; intro i j
      have hi : ¬ k + i.val + 1 ≤ k := by omega
      have hj : j.val + 1 ≤ k := by have := j.isLt; omega
      simp only [hankelMat, evenOddPermOdd, hi, hj, ↓reduceDIte]
      rw [show 2 * (k + i.val + 1 - (k + 1)) + 1 + 2 * (j.val + 1) + 0 = 2 * (i.val + j.val + 1) + 1 by omega,
        rueppel_two_mul_add_one]
    rw [hA, hB]
  · simp only [hankelMat, evenOddPermOdd, Nat.zero_le, ↓reduceDIte]
    exact rueppel_zero
  · intro j
    have hj : j.val + 1 ≤ k := by have := j.isLt; omega
    simp only [hankelMat, evenOddPermOdd, Nat.zero_le, hj, ↓reduceDIte]
    rw [show 2 * 0 + 2 * (j.val + 1) + 0 = 2 * j.val + 2 by omega]
    exact rueppel_two_mul_succ j.val
  · intro i
    have hi : i.val + 1 ≤ k := by have := i.isLt; omega
    simp only [hankelMat, evenOddPermOdd, Nat.zero_le, hi, ↓reduceDIte]
    rw [show 2 * (i.val + 1) + 2 * 0 + 0 = 2 * i.val + 2 by omega]
    exact rueppel_two_mul_succ i.val
  · intro i j
    have hi : i.val + 1 ≤ k := by have := i.isLt; omega
    have hj : j.val + 1 ≤ k := by have := j.isLt; omega
    simp only [hankelMat, evenOddPermOdd, hi, hj, ↓reduceDIte]
    rw [show 2 * (i.val + 1) + 2 * (j.val + 1) + 0 = 2 * (i.val + j.val + 1) + 2 by omega]
    exact rueppel_two_mul_succ (i.val + j.val + 1)
  · intro i j
    have hi : ¬ k + i.val + 1 ≤ k := by omega
    have hj : ¬ k + j.val + 1 ≤ k := by omega
    simp only [hankelMat, evenOddPermOdd, hi, hj, ↓reduceDIte]
    rw [show 2 * (k + i.val + 1 - (k + 1)) + 1 + (2 * (k + j.val + 1 - (k + 1)) + 1) + 0 =
      2 * (i.val + j.val) + 2 by omega]
    exact rueppel_two_mul_succ (i.val + j.val)

theorem rueppel_H1_split {p q : Nat} (hq : q ≤ p) (hp : p ≤ q + 1) :
    hankelDet rueppel 1 (p + q) = hankelDet rueppel 0 p * hankelDet rueppel 1 q := by
  unfold hankelDet
  rw [← detInt_conj (hankelMat rueppel 1 (p + q)) (evenOddPerm p q hq hp)]
  rw [detInt_blockLowerTri]
  · congr 1
    · apply detInt_congr; intro i j
      simp only [hankelMat, evenOddPerm, i.isLt, j.isLt, ↓reduceDIte]
      rw [show 2 * i.val + 2 * j.val + 1 = 2 * (i.val + j.val) + 1 by omega,
        rueppel_two_mul_add_one]
      rfl
    · apply detInt_congr; intro i j
      simp only [hankelMat, evenOddPerm, show ¬ p + i.val < p by omega, show ¬ p + j.val < p by omega, ↓reduceDIte]
      rw [show 2 * (p + i.val - p) + 1 + (2 * (p + j.val - p) + 1) + 1 = 2 * (i.val + j.val + 1) + 1 by omega,
        rueppel_two_mul_add_one]
  · intro i j
    simp only [hankelMat, evenOddPerm, i.isLt, show ¬ p + j.val < p by omega, ↓reduceDIte]
    rw [show 2 * i.val + (2 * (p + j.val - p) + 1) + 1 = 2 * (i.val + j.val) + 2 by omega]
    exact rueppel_two_mul_succ (i.val + j.val)

theorem rueppel_H2_even (k : Nat) :
    hankelDet rueppel 2 (k + k) =
    powNegOne k * hankelDet rueppel 1 k * hankelDet rueppel 1 k := by
  unfold hankelDet
  rw [← detInt_conj (hankelMat rueppel 2 (k + k)) (evenOddPerm k k (Nat.le_refl k) (by omega))]
  rw [detInt_blockAntiDiag]
  · have hA : detInt (fun i j : Fin k =>
        hankelMat rueppel 2 (k + k)
          ((evenOddPerm k k (Nat.le_refl k) (by omega)).toFun ⟨i.val, by omega⟩)
          ((evenOddPerm k k (Nat.le_refl k) (by omega)).toFun ⟨k + j.val, by omega⟩)) =
        detInt (hankelMat rueppel 1 k) := by
      apply detInt_congr; intro i j
      simp only [hankelMat, evenOddPerm, i.isLt, show ¬ k + j.val < k by omega, ↓reduceDIte]
      rw [show 2 * i.val + (2 * (k + j.val - k) + 1) + 2 = 2 * (i.val + j.val + 1) + 1 by omega,
        rueppel_two_mul_add_one]
    have hB : detInt (fun i j : Fin k =>
        hankelMat rueppel 2 (k + k)
          ((evenOddPerm k k (Nat.le_refl k) (by omega)).toFun ⟨k + i.val, by omega⟩)
          ((evenOddPerm k k (Nat.le_refl k) (by omega)).toFun ⟨j.val, by omega⟩)) =
        detInt (hankelMat rueppel 1 k) := by
      apply detInt_congr; intro i j
      simp only [hankelMat, evenOddPerm, j.isLt, show ¬ k + i.val < k by omega, ↓reduceDIte]
      rw [show 2 * (k + i.val - k) + 1 + 2 * j.val + 2 = 2 * (i.val + j.val + 1) + 1 by omega,
        rueppel_two_mul_add_one]
    rw [hA, hB]
  · intro i j
    simp only [hankelMat, evenOddPerm, show ¬ k + i.val < k by omega, show ¬ k + j.val < k by omega, ↓reduceDIte]
    rw [show 2 * (k + i.val - k) + 1 + (2 * (k + j.val - k) + 1) + 2 = 2 * (i.val + j.val + 1) + 2 by omega]
    exact rueppel_two_mul_succ (i.val + j.val + 1)

theorem rueppel_H2_odd (k : Nat) :
    hankelDet rueppel 2 (2 * k + 1) = 0 := by
  unfold hankelDet
  let π : Perm (2 * k + 1) :=
    { toFun := fun i =>
        if hi : i.val ≤ k then ⟨2 * i.val, by omega⟩
        else ⟨2 * (i.val - (k + 1)) + 1, by have := i.isLt; omega⟩
      invFun := fun j =>
        if hj : j.val % 2 = 0 then ⟨j.val / 2, by have := j.isLt; omega⟩
        else ⟨k + 1 + j.val / 2, by have := j.isLt; omega⟩
      left_inv := fun i => by
        apply Fin.ext
        by_cases hi : i.val ≤ k
        · simp only [hi, ↓reduceDIte]
          have hev : (2 * i.val) % 2 = 0 := by omega
          simp only [hev, ↓reduceDIte]; omega
        · simp only [hi, ↓reduceDIte]
          have hodd : ¬ (2 * (i.val - (k + 1)) + 1) % 2 = 0 := by omega
          simp only [hodd, ↓reduceDIte]; omega
      right_inv := fun j => by
        apply Fin.ext
        by_cases hj : j.val % 2 = 0
        · simp only [hj, ↓reduceDIte]
          have hle : j.val / 2 ≤ k := by have := j.isLt; omega
          simp only [hle, ↓reduceDIte]; omega
        · simp only [hj, ↓reduceDIte]
          have hgt : ¬ k + 1 + j.val / 2 ≤ k := by omega
          simp only [hgt, ↓reduceDIte]; omega }
  rw [← detInt_conj (hankelMat rueppel 2 (2 * k + 1)) π]
  apply detInt_odd_zeroBlock
  intro i j hi hj
  simp only [hankelMat, π, hi, hj, ↓reduceDIte]
  rw [show 2 * i.val + 2 * j.val + 2 = 2 * (i.val + j.val) + 2 by omega]
  exact rueppel_two_mul_succ (i.val + j.val)

-- Joint strong induction proving exact closed forms for H_m^(0)(r), H_m^(1)(r), H_m^(2)(r)
theorem rueppel_H0_H1_exact (m : Nat) :
    hankelDet rueppel 0 m = powNegOne (m / 2) ∧
    hankelDet rueppel 1 m = powNegOne (m * (m + 1) / 2 + runsOfOnes m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      constructor
      · rfl
      · rw [runsOfOnes_zero]; rfl
    | succ m' =>
      by_cases hev : (m' + 1) % 2 = 0
      · let k := (m' + 1) / 2
        have hm : m' + 1 = k + k := by omega
        have hklt : k < m' + 1 := by omega
        have hih := ih k hklt
        have hH0 : hankelDet rueppel 0 (m' + 1) = powNegOne ((m' + 1) / 2) := by
          rw [hm, rueppel_H0_even, hih.1]
          rw [Int.mul_assoc, powNegOne_mul_self, Int.mul_one]
          congr 1; omega
        have hH1 : hankelDet rueppel 1 (m' + 1) = powNegOne ((m' + 1) * (m' + 1 + 1) / 2 + runsOfOnes (m' + 1)) := by
          rw [hm, rueppel_H1_split (Nat.le_refl k) (by omega), hih.1, hih.2, ← powNegOne_add]
          apply powNegOne_mod2
          have hpar := rueppel_H1_parity (m' + 1)
          have h1 : (m' + 1 + 1) / 2 / 2 = k / 2 := by omega
          have h2 : (m' + 1) / 2 = k := by omega
          rw [h1, h2] at hpar
          rw [← hm]; omega
        exact ⟨hH0, hH1⟩
      · let k := m' / 2
        have hm : m' + 1 = (k + k) + 1 := by omega
        have hklt : k < m' + 1 := by omega
        have hihk := ih k hklt
        have hH0 : hankelDet rueppel 0 (m' + 1) = powNegOne ((m' + 1) / 2) := by
          rw [hm, rueppel_H0_odd, hihk.2]
          rw [Int.mul_assoc, powNegOne_mul_self, Int.mul_one]
          congr 1; omega
        have hH1 : hankelDet rueppel 1 (m' + 1) = powNegOne ((m' + 1) * (m' + 1 + 1) / 2 + runsOfOnes (m' + 1)) := by
          by_cases hk0 : k = 0
          · have hm1 : m' + 1 = 1 := by omega
            rw [hm1]
            have hdet1 : hankelDet rueppel 1 1 = detInt (fun _ _ : Fin 1 => (1 : Int)) := by
              unfold hankelDet
              apply detInt_congr; intro i j
              simp only [hankelMat, show i.val = 0 by omega, show j.val = 0 by omega]
              rw [show 0 + 0 + 1 = 2 * 0 + 1 by omega, rueppel_two_mul_add_one, rueppel_zero]
            have hdet1_val : detInt (fun _ _ : Fin 1 => (1 : Int)) = 1 := by decide
            have hruns1 : runsOfOnes 1 = 1 := by
              rw [show (1 : Nat) = 2 * 0 + 1 by omega, runsOfOnes_two_mul_add_one, runsOfOnes_zero]
              simp
            rw [hdet1, hdet1_val, hruns1]; rfl
          · have hk1lt : k + 1 < m' + 1 := by omega
            have hihk1 := ih (k + 1) hk1lt
            have hm2 : m' + 1 = (k + 1) + k := by omega
            rw [hm2, rueppel_H1_split (by omega) (by omega), hihk1.1, hihk.2, ← powNegOne_add]
            apply powNegOne_mod2
            have hpar := rueppel_H1_parity (m' + 1)
            have h1 : (m' + 1 + 1) / 2 / 2 = (k + 1) / 2 := by omega
            have h2 : (m' + 1) / 2 = k := by omega
            rw [h1, h2] at hpar
            rw [← hm2]; omega
        exact ⟨hH0, hH1⟩

theorem rueppel_H0_exact (m : Nat) :
    hankelDet rueppel 0 m = powNegOne (m / 2) :=
  (rueppel_H0_H1_exact m).1

theorem rueppel_H1_exact (m : Nat) :
    hankelDet rueppel 1 m = powNegOne (m * (m + 1) / 2 + runsOfOnes m) :=
  (rueppel_H0_H1_exact m).2

theorem rueppel_H2_exact (m : Nat) :
    hankelDet rueppel 2 m = if m % 2 = 0 then powNegOne (m / 2) else 0 := by
  by_cases hev : m % 2 = 0
  · let k := m / 2
    have hm : m = k + k := by omega
    rw [hm, rueppel_H2_even, rueppel_H1_exact]
    rw [Int.mul_assoc, powNegOne_mul_self, Int.mul_one]
    simp only [show (k + k) % 2 = 0 by omega, ↓reduceIte]
    congr 1; omega
  · let k := m / 2
    have hm : m = 2 * k + 1 := by omega
    rw [hm, rueppel_H2_odd]
    simp only [show ¬ (2 * k + 1) % 2 = 0 by omega, ↓reduceIte]


-- ============================================================================
-- Section 7: Four Universal Exact ℤ Determinant & Inversion Lemmas (U1–U4)
-- ============================================================================

theorem detInt_cast {n m : Nat} (h : n = m) (M : Fin n → Fin n → Int) :
    detInt M = detInt (fun i j : Fin m => M ⟨i.val, h ▸ i.isLt⟩ ⟨j.val, h ▸ j.isLt⟩) := by
  subst h; rfl

theorem detInt_swap_cols {n : Nat} (M : Fin n → Fin n → Int) {c₁ c₂ : Fin n} (hne : c₁ ≠ c₂) :
    detInt (fun i j => M i ((Perm.swap c₁ c₂).toFun j)) = -detInt M := by
  rw [← detInt_transpose (fun i j => M i ((Perm.swap c₁ c₂).toFun j))]
  rw [detInt_swap_rows (fun i j => M j i) hne]
  rw [detInt_transpose]

theorem detInt_zero_row {n : Nat} (M : Fin n → Fin n → Int) (r₀ : Fin n)
    (hzero : ∀ j : Fin n, M r₀ j = 0) : detInt M = 0 := by
  unfold detInt
  rw [sumListInt_congr (g := fun _ => 0) (fun σ _ => by
    have hp : prodInt n (fun i => if h : i < n then M ⟨i, h⟩ (σ.toFun ⟨i, h⟩) else 1) = 0 := by
      apply prodInt_zero_of_exists r₀.val r₀.isLt
      simp only [r₀.isLt, ↓reduceDIte]
      have hr : (⟨r₀.val, r₀.isLt⟩ : Fin n) = r₀ := Fin.ext rfl
      rw [hr, hzero]
    rw [hp, Int.mul_zero]), sumListInt_zero]

theorem detInt_row_scale {n : Nat} (M : Fin n → Fin n → Int) (r₀ : Fin n) (c : Int) :
    detInt (fun i j => if i = r₀ then c * M r₀ j else M i j) = c * detInt M := by
  let A : Fin n → Fin n → Int := fun i j => if i = r₀ then 0 else M i j
  have hlin := detInt_row_linear r₀ c
    (fun i j => if i = r₀ then c * M r₀ j else M i j) A M
    (fun j => by simp [A])
    (fun i hi j => by simp [A, hi])
    (fun i hi j => by simp [hi])
  have hA : detInt A = 0 := detInt_zero_row A r₀ (fun j => by simp [A])
  rw [hlin, hA, Int.zero_add]

theorem detInt_col_scale {n : Nat} (M : Fin n → Fin n → Int) (c₀ : Fin n) (c : Int) :
    detInt (fun i j => if j = c₀ then c * M i c₀ else M i j) = c * detInt M := by
  rw [← detInt_transpose (fun i j => if j = c₀ then c * M i c₀ else M i j)]
  rw [detInt_row_scale (fun i j => M j i) c₀ c]
  rw [detInt_transpose]

theorem detInt_leading_row_one {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Int)
    (h00 : M ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ = 1)
    (hrow0 : ∀ j : Fin n, M ⟨0, Nat.zero_lt_succ n⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = 0) :
    detInt M = detInt (fun i j : Fin n =>
      M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
  rw [← detInt_transpose M]
  rw [detInt_leading_one (fun i j => M j i) h00 hrow0]
  rw [detInt_transpose]

theorem detInt_leading_entry {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Int) (c : Int)
    (h00 : M ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ = c)
    (hcol0 : ∀ i : Fin n, M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ n⟩ = 0) :
    detInt M = c * detInt (fun i j : Fin n =>
      M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
  let N : Fin (n + 1) → Fin (n + 1) → Int := fun i j =>
    if j.val = 0 then (if i.val = 0 then 1 else 0) else M i j
  have hMN : detInt M = detInt (fun i j => if j = ⟨0, Nat.zero_lt_succ n⟩ then c * N i ⟨0, Nat.zero_lt_succ n⟩ else N i j) := by
    apply detInt_congr; intro i j
    by_cases hj : j = ⟨0, Nat.zero_lt_succ n⟩
    · subst hj
      simp only [N, ↓reduceIte]
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
        subst hi0; simp only [↓reduceIte, Int.mul_one, h00]
      · simp only [hi, ↓reduceIte, Int.mul_zero]
        have hip : i = ⟨(i.val - 1) + 1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hip]; exact hcol0 ⟨i.val - 1, by have := i.isLt; omega⟩
    · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [N, hj, hj0, ↓reduceIte]
  rw [hMN, detInt_col_scale N ⟨0, Nat.zero_lt_succ n⟩ c]
  congr 1
  rw [detInt_leading_one N (by simp only [N, ↓reduceIte]) (fun i => by simp only [N, Nat.succ_ne_zero, ↓reduceIte])]
  apply detInt_congr; intro i j
  simp only [N, Nat.succ_ne_zero, ↓reduceIte]

-- Lemma U2: Top-Left Entry Perturbation
theorem detInt_add_topLeft {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Int) (c : Int) :
    detInt (fun i j => if i.val = 0 ∧ j.val = 0 then M i j + c else M i j) =
    detInt M + c * detInt (fun i j : Fin n =>
      M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
  let B : Fin (n + 1) → Fin (n + 1) → Int := fun i j =>
    if i.val = 0 then (if j.val = 0 then 1 else 0) else M i j
  have hlin := detInt_row_linear ⟨0, Nat.zero_lt_succ n⟩ c
    (fun i j => if i.val = 0 ∧ j.val = 0 then M i j + c else M i j) M B
    (fun j => by
      by_cases hj : j.val = 0
      · simp only [B, hj, and_self, ↓reduceIte, Int.mul_one]
      · simp only [B, hj, and_false, ↓reduceIte, Int.mul_zero, Int.add_zero])
    (fun i hi j => by
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp only [hi0, false_and, ↓reduceIte])
    (fun i hi j => by
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp only [B, hi0, false_and, ↓reduceIte])
  rw [hlin]
  congr 1; congr 1
  rw [detInt_leading_row_one B (by simp only [B, ↓reduceIte]) (fun j => by simp only [B, Nat.succ_ne_zero, ↓reduceIte])]
  apply detInt_congr; intro i j
  simp only [B, Nat.succ_ne_zero, ↓reduceIte]

-- Lemma U1: Rank-1 Off-Diagonal Block Determinant
theorem detInt_rank1_offDiag {p q : Nat}
    (M : Fin ((p + 1) + (q + 1)) → Fin ((p + 1) + (q + 1)) → Int) (s : Int)
    (htr : ∀ (i : Fin (p + 1)) (j : Fin (q + 1)),
      M ⟨i.val, by omega⟩ ⟨(p + 1) + j.val, by omega⟩ =
        if i.val = 0 ∧ j.val = 0 then s else 0)
    (hbl : ∀ (i : Fin (q + 1)) (j : Fin (p + 1)),
      M ⟨(p + 1) + i.val, by omega⟩ ⟨j.val, by omega⟩ =
        if i.val = 0 ∧ j.val = 0 then s else 0) :
    detInt M =
      detInt (fun i j : Fin (p + 1) => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) *
      detInt (fun i j : Fin (q + 1) => M ⟨(p + 1) + i.val, by omega⟩ ⟨(p + 1) + j.val, by omega⟩) -
      s * s *
      detInt (fun i j : Fin p => M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) *
      detInt (fun i j : Fin q => M ⟨(p + 1) + (i.val + 1), by omega⟩ ⟨(p + 1) + (j.val + 1), by omega⟩) := by
  let M1 : Fin ((p + 1) + (q + 1)) → Fin ((p + 1) + (q + 1)) → Int := fun i j =>
    if i.val = 0 ∧ j.val = p + 1 then 0 else M i j
  let M2 : Fin ((p + 1) + (q + 1)) → Fin ((p + 1) + (q + 1)) → Int := fun i j =>
    if i.val = 0 then (if j.val = p + 1 then 1 else 0) else M i j
  have hlin : detInt M = detInt M1 + s * detInt M2 := by
    apply detInt_row_linear ⟨0, by omega⟩ s M M1 M2
    · intro j
      by_cases hj : j.val = p + 1
      · simp only [M1, M2, hj, and_self, ↓reduceIte, Int.zero_add, Int.mul_one]
        have hjp : j = ⟨(p + 1) + 0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjp]
        simpa using htr ⟨0, by omega⟩ ⟨0, by omega⟩
      · simp only [M1, M2, hj, and_false, ↓reduceIte, Int.mul_zero, Int.add_zero]
    · intro i hi j
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp only [M1, hi0, false_and, ↓reduceIte]
    · intro i hi j
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp only [M2, hi0, ↓reduceIte]
  have hM1 : detInt M1 =
      detInt (fun i j : Fin (p + 1) => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) *
      detInt (fun i j : Fin (q + 1) => M ⟨(p + 1) + i.val, by omega⟩ ⟨(p + 1) + j.val, by omega⟩) := by
    rw [detInt_blockLowerTri M1]
    · congr 1
      · apply detInt_congr; intro i j
        have hne : j.val ≠ p + 1 := by have := j.isLt; omega
        simp only [M1, hne, and_false, ↓reduceIte]
      · apply detInt_congr; intro i j
        have hne : (p + 1) + i.val ≠ 0 := by omega
        simp only [M1, hne, false_and, ↓reduceIte]
    · intro i j
      by_cases h0 : i.val = 0 ∧ j.val = 0
      · rcases h0 with ⟨hi0, hj0⟩
        simp only [M1, hi0, hj0, Nat.add_zero, and_self, ↓reduceIte]
      · have hne : ¬ (i.val = 0 ∧ (p + 1) + j.val = p + 1) := by omega
        simp only [M1, hne, ↓reduceIte]
        rw [htr i j]
        simp only [h0, ↓reduceIte]
  let c0 : Fin ((p + 1) + (q + 1)) := ⟨0, by omega⟩
  let cp : Fin ((p + 1) + (q + 1)) := ⟨p + 1, by omega⟩
  have hne_c : c0 ≠ cp := by
    intro h; have := congrArg Fin.val h; dsimp [c0, cp] at this; omega
  let M3 : Fin ((p + 1) + (q + 1)) → Fin ((p + 1) + (q + 1)) → Int :=
    fun i j => M2 i ((Perm.swap c0 cp).toFun j)
  have hM2_M3 : detInt M2 = -detInt M3 := by
    have hsw := detInt_swap_cols M2 hne_c
    change detInt M3 = -detInt M2 at hsw
    omega
  have hcast_eq : (p + 1) + (q + 1) = (p + (q + 1)) + 1 := by omega
  let M3c : Fin ((p + (q + 1)) + 1) → Fin ((p + (q + 1)) + 1) → Int :=
    fun i j => M3 ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩
  have hM3_eq : detInt M3 = detInt M3c := detInt_cast hcast_eq M3
  have hM3c_lead : detInt M3c = detInt (fun i j : Fin (p + (q + 1)) =>
      M3c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
    apply detInt_leading_row_one M3c
    · simp only [M3c, M3, M2, Perm.swap, c0, cp, ↓reduceIte]
    · intro j
      have hne0 : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin ((p + 1) + (q + 1))) ≠ c0 := by
        intro h; have := congrArg Fin.val h; dsimp [c0] at this; omega
      simp only [M3c, M3, M2, Perm.swap, hne0, ↓reduceIte]
      by_cases hjp : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin ((p + 1) + (q + 1))) = cp
      · simp only [hjp, ↓reduceIte, c0, show (0 : Nat) ≠ p + 1 by omega]
      · have hjv : j.val + 1 ≠ p + 1 := fun h => hjp (Fin.ext (by dsimp [cp]; exact h))
        simp only [hjp, hjv, ↓reduceIte]
  let M4 : Fin (p + (q + 1)) → Fin (p + (q + 1)) → Int :=
    fun i j => M3c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  have hM4_bl : ∀ (i : Fin (q + 1)) (j : Fin p),
      M4 ⟨p + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
    intro i j
    have hne0 : (⟨j.val + 1, by omega⟩ : Fin ((p + 1) + (q + 1))) ≠ c0 := by
      intro h; have := congrArg Fin.val h; dsimp [c0] at this; omega
    have hnep : (⟨j.val + 1, by omega⟩ : Fin ((p + 1) + (q + 1))) ≠ cp := by
      intro h; have := congrArg Fin.val h; dsimp [cp] at this; have := j.isLt; omega
    have hi0 : p + i.val + 1 ≠ 0 := by omega
    simp only [M4, M3c, M3, M2, Perm.swap, hne0, hnep, hi0, ↓reduceIte]
    have hrow : (⟨p + i.val + 1, by omega⟩ : Fin ((p + 1) + (q + 1))) = ⟨(p + 1) + i.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hrow]
    have hval := hbl i ⟨j.val + 1, by omega⟩
    simp only [Nat.succ_ne_zero, and_false, ↓reduceIte] at hval
    exact hval
  have hM4 : detInt M4 =
      detInt (fun i j : Fin p => M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) *
      (s * detInt (fun i j : Fin q => M ⟨(p + 1) + (i.val + 1), by omega⟩ ⟨(p + 1) + (j.val + 1), by omega⟩)) := by
    rw [← detInt_transpose M4]
    rw [detInt_blockLowerTri (fun i j => M4 j i) (fun i j => hM4_bl j i)]
    congr 1
    · rw [detInt_transpose]
      apply detInt_congr; intro i j
      have hne0 : (⟨j.val + 1, by omega⟩ : Fin ((p + 1) + (q + 1))) ≠ c0 := by
        intro h; have := congrArg Fin.val h; dsimp [c0] at this; omega
      have hnep : (⟨j.val + 1, by omega⟩ : Fin ((p + 1) + (q + 1))) ≠ cp := by
        intro h; have := congrArg Fin.val h; dsimp [cp] at this; have := j.isLt; omega
      simp only [M4, M3c, M3, M2, Perm.swap, hne0, hnep, Nat.succ_ne_zero, ↓reduceIte]
    · rw [detInt_transpose]
      let C : Fin (q + 1) → Fin (q + 1) → Int :=
        fun i j => M4 ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩
      change detInt C = s * detInt (fun i j : Fin q =>
        M ⟨(p + 1) + (i.val + 1), by omega⟩ ⟨(p + 1) + (j.val + 1), by omega⟩)
      rw [detInt_leading_entry C s]
      · congr 1
        apply detInt_congr; intro i j
        have hne0 : (⟨p + (j.val + 1) + 1, by omega⟩ : Fin ((p + 1) + (q + 1))) ≠ c0 := by
          intro h; have := congrArg Fin.val h; dsimp [c0] at this; omega
        have hnep : (⟨p + (j.val + 1) + 1, by omega⟩ : Fin ((p + 1) + (q + 1))) ≠ cp := by
          intro h; have := congrArg Fin.val h; dsimp [cp] at this; omega
        simp only [C, M4, M3c, M3, M2, Perm.swap, hne0, hnep, Nat.succ_ne_zero, ↓reduceIte]
        congr 1 <;> (apply Fin.ext; dsimp; omega)
      · have heqp : (⟨p + 0 + 1, by omega⟩ : Fin ((p + 1) + (q + 1))) = cp :=
          Fin.ext (by dsimp [cp])
        simp only [C, M4, M3c, M3, M2, Perm.swap, heqp, Nat.succ_ne_zero, ↓reduceIte]
        have hne_pc : cp ≠ c0 := hne_c.symm
        simp only [hne_pc, ↓reduceIte]
        have hrow : cp = ⟨(p + 1) + 0, by omega⟩ := Fin.ext (by dsimp [cp])
        rw [hrow]
        simpa [c0] using hbl ⟨0, by omega⟩ ⟨0, by omega⟩
      · intro i
        have heqp : (⟨p + 0 + 1, by omega⟩ : Fin ((p + 1) + (q + 1))) = cp :=
          Fin.ext (by dsimp [cp])
        simp only [C, M4, M3c, M3, M2, Perm.swap, heqp, Nat.succ_ne_zero, ↓reduceIte]
        have hrow : (⟨p + (i.val + 1) + 1, by omega⟩ : Fin ((p + 1) + (q + 1))) =
            ⟨(p + 1) + (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hrow]
        have hval := hbl ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, by omega⟩
        simp only [Nat.succ_ne_zero, false_and, ↓reduceIte] at hval
        exact hval
  rw [hlin, hM1, hM2_M3, hM3_eq, hM3c_lead, hM4]
  generalize detInt (fun i j : Fin (p + 1) => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) *
      detInt (fun i j : Fin (q + 1) => M ⟨(p + 1) + i.val, by omega⟩ ⟨(p + 1) + j.val, by omega⟩) = X
  generalize detInt (fun i j : Fin p => M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) = Y
  generalize detInt (fun i j : Fin q => M ⟨(p + 1) + (i.val + 1), by omega⟩ ⟨(p + 1) + (j.val + 1), by omega⟩) = Z
  rw [Int.mul_neg, ← Int.sub_eq_add_neg]
  congr 1
  rw [← Int.mul_assoc s, Int.mul_comm s Y, Int.mul_assoc Y s, ← Int.mul_assoc s s Z,
    ← Int.mul_assoc Y (s * s), Int.mul_comm Y (s * s)]

-- Formal power-series inverse symmetry, uniqueness, and even expansion
theorem IsPowerSeriesInv.symm {g f : Nat → Int} (h : IsPowerSeriesInv g f) :
    IsPowerSeriesInv f g := by
  refine ⟨isPowerSeriesInv_f0 h, fun n => ?_⟩
  rw [← sumInt_rev (n + 1) (fun r => f r * g (n - r))]
  have heq : sumInt (n + 1) (fun k => f (n + 1 - 1 - k) * g (n - (n + 1 - 1 - k))) =
      sumInt (n + 1) (fun r => g r * f (n - r)) := by
    apply sumInt_congr; intro k hk
    rw [Int.mul_comm]
    congr 1
    · congr 1; omega
  rw [heq]
  exact h.2 n

theorem IsPowerSeriesInv.unique {g f₁ f₂ : Nat → Int}
    (h1 : IsPowerSeriesInv g f₁) (h2 : IsPowerSeriesInv g f₂) : ∀ n, f₁ n = f₂ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [isPowerSeriesInv_f0 h1, isPowerSeriesInv_f0 h2]
    | succ k =>
      have e1 := h1.2 (k + 1)
      have e2 := h2.2 (k + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at e1 e2
      have hshift : ∀ m (h : Nat → Int), sumInt (m + 1) h = h 0 + sumInt m (fun r => h (r + 1)) := by
        intro m h; induction m with
        | zero => simp [sumInt]
        | succ m ihm => rw [sumInt, ihm, sumInt]; omega
      rw [hshift (k + 1)] at e1 e2
      simp only [h1.1, Int.one_mul, Nat.sub_zero] at e1 e2
      have htail : sumInt (k + 1) (fun r => g (r + 1) * f₁ (k + 1 - (r + 1))) =
          sumInt (k + 1) (fun r => g (r + 1) * f₂ (k + 1 - (r + 1))) := by
        apply sumInt_congr; intro r hr
        rw [ih (k + 1 - (r + 1)) (by omega)]
      rw [htail] at e1
      omega

def evenExpand (a : Nat → Int) (n : Nat) : Int :=
  if n % 2 = 0 then a (n / 2) else 0

theorem sumInt_even_odd (k : Nat) (h : Nat → Int) :
    sumInt (2 * k + 1) h = sumInt (k + 1) (fun r => h (2 * r)) + sumInt k (fun r => h (2 * r + 1)) := by
  induction k with
  | zero => simp [sumInt]
  | succ k ih =>
    have hstep : sumInt (2 * (k + 1) + 1) h = sumInt (2 * k + 1) h + h (2 * k + 1) + h (2 * k + 2) := by
      rw [show 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 by omega]
      simp only [sumInt]
    rw [hstep, ih]
    simp only [sumInt]
    have h1 : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [h1]; omega

theorem sumInt_even_odd_even (k : Nat) (h : Nat → Int) :
    sumInt (2 * k) h = sumInt k (fun r => h (2 * r)) + sumInt k (fun r => h (2 * r + 1)) := by
  induction k with
  | zero => simp [sumInt]
  | succ k ih =>
    have hstep : sumInt (2 * (k + 1)) h = sumInt (2 * k) h + h (2 * k) + h (2 * k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      simp only [sumInt]
    rw [hstep, ih]
    simp only [sumInt]; omega

theorem isPowerSeriesInv_evenExpand {g f : Nat → Int} (h : IsPowerSeriesInv g f) :
    IsPowerSeriesInv (evenExpand g) (evenExpand f) := by
  refine ⟨by simp [evenExpand, h.1], fun n => ?_⟩
  by_cases hev : n % 2 = 0
  · let k := n / 2
    have hn : n = 2 * k := by omega
    rw [hn, sumInt_even_odd]
    have hodd : sumInt k (fun r => evenExpand g (2 * r + 1) * evenExpand f (2 * k - (2 * r + 1))) = 0 := by
      rw [sumInt_congr (g := fun _ => 0) (fun r _ => by
        have ho : ¬ (2 * r + 1) % 2 = 0 := by omega
        simp only [evenExpand, ho, ↓reduceIte, Int.zero_mul]), sumInt_zero]
    rw [hodd, Int.add_zero]
    have heven : sumInt (k + 1) (fun r => evenExpand g (2 * r) * evenExpand f (2 * k - 2 * r)) =
        sumInt (k + 1) (fun r => g r * f (k - r)) := by
      apply sumInt_congr; intro r hr
      have h1 : (2 * r) % 2 = 0 := by omega
      have h2 : (2 * k - 2 * r) % 2 = 0 := by omega
      simp only [evenExpand, h1, h2, ↓reduceIte]
      congr 1
      · congr 1; omega
      · congr 1; omega
    rw [heven, h.2 k]
    by_cases hk : k = 0
    · simp [hk]
    · have h2k : 2 * k ≠ 0 := by omega
      simp [hk, h2k]
  · let k := n / 2
    have hn : n = 2 * k + 1 := by omega
    have hne : 2 * k + 1 ≠ 0 := by omega
    rw [hn, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, sumInt_even_odd_even]
    simp only [hne, ↓reduceIte]
    have h1 : sumInt (k + 1) (fun r => evenExpand g (2 * r) * evenExpand f (2 * k + 1 - 2 * r)) = 0 := by
      rw [sumInt_congr (g := fun _ => 0) (fun r hr => by
        have hodd : ¬ (2 * k + 1 - 2 * r) % 2 = 0 := by omega
        simp only [evenExpand, hodd, ↓reduceIte, Int.mul_zero]), sumInt_zero]
    have h2 : sumInt (k + 1) (fun r => evenExpand g (2 * r + 1) * evenExpand f (2 * k + 1 - (2 * r + 1))) = 0 := by
      rw [sumInt_congr (g := fun _ => 0) (fun r _ => by
        have ho : ¬ (2 * r + 1) % 2 = 0 := by omega
        simp only [evenExpand, ho, ↓reduceIte, Int.zero_mul]), sumInt_zero]
    rw [h1, h2]; rfl

-- Helper series constructors: x * g(x) and 1 + x * f(x)
def xMul (a : Nat → Int) (n : Nat) : Int :=
  if n = 0 then 0 else a (n - 1)

def oneAddX (a : Nat → Int) (n : Nat) : Int :=
  if n = 0 then 1 else a (n - 1)

-- Lemma U3: Universal Shift-3 Toeplitz-Hankel Inversion
-- H_m^(3)(f) = (-1)^(m + 1) * H_{m+2}^(0)(x * g(x))
theorem hankelDet_inv_shift3 {g f : Nat → Int} (hinv : IsPowerSeriesInv g f) (m : Nat) :
    hankelDet f 3 m = powNegOne (m + 1) * hankelDet (xMul g) 0 (m + 2) := by
  have hsymm := hinv.symm
  have hf0 := isPowerSeriesInv_f0 hinv
  let L := toeplitzLower f (m + 2)
  let B : Fin (m + 2) → Fin (m + 2) → Int := fun i j =>
    if j.val = 0 then (if i.val = 1 then 1 else 0)
    else if j.val = 1 then (if i.val = 0 then 1 else 0)
    else -f (i.val + j.val - 1)
  let U : Fin (m + 2) → Fin (m + 2) → Int := fun i j =>
    if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if i.val = 1 then (if j.val = 1 then 1 else 0)
    else if j.val < 2 then 0
    else if i.val ≤ j.val then g (j.val - i.val) else 0
  have hmat : matMul L (hankelMat (xMul g) 0 (m + 2)) = matMul B U := by
    funext i j
    unfold matMul L B U toeplitzLower hankelMat
    have hlhs : sumInt (m + 2) (fun k => if hk : k < m + 2 then
        (if k ≤ i.val then f (i.val - k) else 0) * xMul g (k + j.val + 0) else 0) =
        sumInt (i.val + 1) (fun r => f r * xMul g (i.val + j.val - r)) := by
      have hsp := sumInt_split (i.val + 1) (m + 1 - i.val) (fun k => if hk : k < m + 2 then
        (if k ≤ i.val then f (i.val - k) else 0) * xMul g (k + j.val + 0) else 0)
      rw [show (i.val + 1) + (m + 1 - i.val) = m + 2 by have := i.isLt; omega] at hsp
      rw [hsp]
      have htail : sumInt (m + 1 - i.val) (fun t =>
          if hk : i.val + 1 + t < m + 2 then
            (if i.val + 1 + t ≤ i.val then f (i.val - (i.val + 1 + t)) else 0) * xMul g (i.val + 1 + t + j.val + 0)
          else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => 0) (fun t _ => by
          by_cases hk : i.val + 1 + t < m + 2
          · have hnot : ¬ i.val + 1 + t ≤ i.val := by omega
            simp [hk, hnot]
          · simp [hk]), sumInt_zero]
      rw [htail, Int.add_zero]
      rw [← sumInt_rev (i.val + 1) (fun r => f r * xMul g (i.val + j.val - r))]
      apply sumInt_congr; intro k hk
      have hkm : k < m + 2 := by have := i.isLt; omega
      have hki : k ≤ i.val := by omega
      simp only [hkm, hki, ↓reduceDIte, ↓reduceIte]
      congr 1; congr 1; omega
    rw [hlhs]
    have hshift : ∀ q (h : Nat → Int), sumInt (q + 1) h = h 0 + sumInt q (fun s => h (s + 1)) := by
      intro q h; induction q with
      | zero => simp [sumInt]
      | succ q ih => rw [sumInt, ih, sumInt]; omega
    rw [hshift (m + 1), hshift m]
    dsimp only
    by_cases hj0 : j.val = 0
    · have ht1 : (if hk : 0 + 1 < m + 2 then
          (if (0 : Nat) + 1 = 0 then if i.val = 1 then 1 else 0 else if (0 : Nat) + 1 = 1 then if i.val = 0 then 1 else 0 else -f (i.val + (0 + 1) - 1)) *
          (if (0 : Nat) + 1 = 0 then if j.val = 0 then 1 else 0 else if (0 : Nat) + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if 0 + 1 ≤ j.val then g (j.val - (0 + 1)) else 0)
        else 0) = 0 := by simp [hj0]
      have ht2 : sumInt m (fun s =>
          if hk : s + 1 + 1 < m + 2 then
            (if s + 1 + 1 = 0 then if i.val = 1 then 1 else 0 else if s + 1 + 1 = 1 then if i.val = 0 then 1 else 0 else -f (i.val + (s + 1 + 1) - 1)) *
            (if s + 1 + 1 = 0 then if j.val = 0 then 1 else 0 else if s + 1 + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if s + 1 + 1 ≤ j.val then g (j.val - (s + 1 + 1)) else 0)
          else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => 0) (fun s hs => by
          have hs2 : s + 1 + 1 < m + 2 := by omega
          simp [hs2, hj0]), sumInt_zero]
      rw [ht1, ht2, Int.add_zero, Int.add_zero]
      simp only [show 0 < m + 2 by omega, ↓reduceDIte, hj0, ↓reduceIte, Int.mul_one, Nat.add_zero]
      cases hi : i.val with
      | zero => simp [sumInt, xMul]
      | succ k =>
        rw [sumInt]
        have hlast : f (k + 1) * xMul g (k + 1 - (k + 1)) = 0 := by simp [xMul]
        rw [hlast, Int.add_zero]
        have hconv : sumInt (k + 1) (fun r => f r * xMul g (k + 1 - r)) =
            sumInt (k + 1) (fun r => f r * g (k - r)) := by
          apply sumInt_congr; intro r hr
          have hne : k + 1 - r ≠ 0 := by omega
          simp only [xMul, hne, ↓reduceIte]
          congr 1; congr 1; omega
        rw [hconv, hsymm.2 k]
        by_cases hk0 : k = 0 <;> simp [hk0]
    · by_cases hj1 : j.val = 1
      · have ht0 : (if hk : 0 < m + 2 then
            (if (0 : Nat) = 0 then if i.val = 1 then 1 else 0 else if (0 : Nat) = 1 then if i.val = 0 then 1 else 0 else -f (i.val + 0 - 1)) *
            (if (0 : Nat) = 0 then if j.val = 0 then 1 else 0 else if (0 : Nat) = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if 0 ≤ j.val then g (j.val - 0) else 0)
          else 0) = 0 := by simp [hj0]
        have ht2 : sumInt m (fun s =>
            if hk : s + 1 + 1 < m + 2 then
              (if s + 1 + 1 = 0 then if i.val = 1 then 1 else 0 else if s + 1 + 1 = 1 then if i.val = 0 then 1 else 0 else -f (i.val + (s + 1 + 1) - 1)) *
              (if s + 1 + 1 = 0 then if j.val = 0 then 1 else 0 else if s + 1 + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if s + 1 + 1 ≤ j.val then g (j.val - (s + 1 + 1)) else 0)
            else 0) = 0 := by
          rw [sumInt_congr (g := fun _ => 0) (fun s hs => by
            have hs2 : s + 1 + 1 < m + 2 := by omega
            simp [hs2, hj1]), sumInt_zero]
        rw [ht0, ht2, Int.zero_add, Int.add_zero]
        simp only [show 0 + 1 < m + 2 by omega, ↓reduceDIte, hj1,
          show (0 : Nat) + 1 ≠ 0 by omega, show (0 : Nat) + 1 = 1 from rfl, ↓reduceIte, Int.mul_one]
        have hconv : sumInt (i.val + 1) (fun r => f r * xMul g (i.val + 1 - r)) =
            sumInt (i.val + 1) (fun r => f r * g (i.val - r)) := by
          apply sumInt_congr; intro r hr
          have hne : i.val + 1 - r ≠ 0 := by omega
          simp only [xMul, hne, ↓reduceIte]
          congr 1; congr 1; omega
        rw [hconv, hsymm.2 i.val]
      · have hj2 : ¬ j.val < 2 := by omega
        have ht0 : (if hk : 0 < m + 2 then
            (if (0 : Nat) = 0 then if i.val = 1 then 1 else 0 else if (0 : Nat) = 1 then if i.val = 0 then 1 else 0 else -f (i.val + 0 - 1)) *
            (if (0 : Nat) = 0 then if j.val = 0 then 1 else 0 else if (0 : Nat) = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if 0 ≤ j.val then g (j.val - 0) else 0)
          else 0) = 0 := by simp [hj0]
        have ht1 : (if hk : 0 + 1 < m + 2 then
            (if (0 : Nat) + 1 = 0 then if i.val = 1 then 1 else 0 else if (0 : Nat) + 1 = 1 then if i.val = 0 then 1 else 0 else -f (i.val + (0 + 1) - 1)) *
            (if (0 : Nat) + 1 = 0 then if j.val = 0 then 1 else 0 else if (0 : Nat) + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if 0 + 1 ≤ j.val then g (j.val - (0 + 1)) else 0)
          else 0) = 0 := by simp [hj1]
        rw [ht0, ht1, Int.zero_add, Int.zero_add]
        have hconv : sumInt (i.val + 1) (fun r => f r * xMul g (i.val + j.val - r)) =
            sumInt (i.val + 1) (fun r => f r * g (i.val + j.val - 1 - r)) := by
          apply sumInt_congr; intro r hr
          have hne : i.val + j.val - r ≠ 0 := by omega
          simp only [xMul, hne, ↓reduceIte]
          congr 1; congr 1; omega
        rw [hconv]
        have hrhs : sumInt m (fun s =>
            if hk : s + 1 + 1 < m + 2 then
              (if s + 1 + 1 = 0 then if i.val = 1 then 1 else 0 else if s + 1 + 1 = 1 then if i.val = 0 then 1 else 0 else -f (i.val + (s + 1 + 1) - 1)) *
              (if s + 1 + 1 = 0 then if j.val = 0 then 1 else 0 else if s + 1 + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if s + 1 + 1 ≤ j.val then g (j.val - (s + 1 + 1)) else 0)
            else 0) = -sumInt (j.val - 1) (fun s => f (i.val + 1 + s) * g (j.val - 2 - s)) := by
          have hsp := sumInt_split (j.val - 1) (m - (j.val - 1)) (fun s =>
            if hk : s + 1 + 1 < m + 2 then
              (if s + 1 + 1 = 0 then if i.val = 1 then 1 else 0 else if s + 1 + 1 = 1 then if i.val = 0 then 1 else 0 else -f (i.val + (s + 1 + 1) - 1)) *
              (if s + 1 + 1 = 0 then if j.val = 0 then 1 else 0 else if s + 1 + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if s + 1 + 1 ≤ j.val then g (j.val - (s + 1 + 1)) else 0)
            else 0)
          rw [show (j.val - 1) + (m - (j.val - 1)) = m by have := j.isLt; omega] at hsp
          rw [hsp]
          have htail : sumInt (m - (j.val - 1)) (fun t =>
              if hk : (j.val - 1) + t + 1 + 1 < m + 2 then
                (if (j.val - 1) + t + 1 + 1 = 0 then if i.val = 1 then 1 else 0 else if (j.val - 1) + t + 1 + 1 = 1 then if i.val = 0 then 1 else 0 else -f (i.val + ((j.val - 1) + t + 1 + 1) - 1)) *
                (if (j.val - 1) + t + 1 + 1 = 0 then if j.val = 0 then 1 else 0 else if (j.val - 1) + t + 1 + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if (j.val - 1) + t + 1 + 1 ≤ j.val then g (j.val - ((j.val - 1) + t + 1 + 1)) else 0)
              else 0) = 0 := by
            rw [sumInt_congr (g := fun _ => 0) (fun t _ => by
              by_cases hk : (j.val - 1) + t + 1 + 1 < m + 2
              · have hnot : ¬ (j.val - 1) + t + 1 + 1 ≤ j.val := by omega
                simp [hk, hj2, hnot]
              · simp [hk]), sumInt_zero]
          rw [htail, Int.add_zero, ← sumInt_neg]
          apply sumInt_congr; intro s hs
          have hsm : s + 1 + 1 < m + 2 := by have := j.isLt; omega
          have hsj : s + 1 + 1 ≤ j.val := by omega
          have hn1 : s + 1 + 1 ≠ 1 := by omega
          simp only [hsm, hsj, Nat.succ_ne_zero, hn1, hj2, ↓reduceDIte, ↓reduceIte, Int.neg_mul]
          congr 1; congr 1
          · congr 1; omega
          · congr 1; omega
        rw [hrhs]
        have htot := hsymm.2 (i.val + j.val - 1)
        have hne0 : i.val + j.val - 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte] at htot
        rw [show i.val + j.val - 1 + 1 = (i.val + 1) + (j.val - 1) by omega, sumInt_split] at htot
        have hrem : sumInt (j.val - 1) (fun s => f (i.val + 1 + s) * g (i.val + j.val - 1 - (i.val + 1 + s))) =
            sumInt (j.val - 1) (fun s => f (i.val + 1 + s) * g (j.val - 2 - s)) := by
          apply sumInt_congr; intro s _; congr 1; congr 1; omega
        rw [hrem] at htot
        omega
  have h1 : detInt (matMul L (hankelMat (xMul g) 0 (m + 2))) = hankelDet (xMul g) 0 (m + 2) :=
    detInt_unitLower_mul L (hankelMat (xMul g) 0 (m + 2))
      (fun i => by simp [L, toeplitzLower, hf0])
      (fun i j hij => by
        have hnot : ¬ j.val ≤ i.val := by omega
        simp [L, toeplitzLower, hnot])
  have h2 : detInt (matMul B U) = detInt B :=
    detInt_mul_unitUpper B U
      (fun i => by
        dsimp only [U]
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases h1 : i.val = 1
          · simp [h1]
          · have h2 : ¬ i.val < 2 := by omega
            simp [h0, h1, h2, hinv.1])
      (fun i j hij => by
        dsimp only [U]
        by_cases h0 : i.val = 0
        · have hj0 : j.val ≠ 0 := by omega
          simp [h0, hj0]
        · by_cases h1 : i.val = 1
          · have hj1 : j.val ≠ 1 := by omega
            simp [h1, hj1]
          · by_cases hj2 : j.val < 2
            · simp [h0, h1, hj2]
            · have hnot : ¬ i.val ≤ j.val := by omega
              simp [h0, h1, hj2, hnot])
  have h3 : detInt B = powNegOne (m + 1) * hankelDet f 3 m := by
    let c0 : Fin (m + 2) := ⟨0, by omega⟩
    let c1 : Fin (m + 2) := ⟨1, by omega⟩
    have hne : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
    let B' : Fin (m + 2) → Fin (m + 2) → Int := fun i j => B i ((Perm.swap c0 c1).toFun j)
    have hsw : detInt B = -detInt B' := by
      have h := detInt_swap_cols B hne
      change detInt B' = -detInt B at h; omega
    rw [hsw]
    rw [detInt_leading_one B'
      (by simp [B', B, Perm.swap, c0, c1])
      (fun i => by simp [B', B, Perm.swap, c0, c1])]
    let B'' : Fin (m + 1) → Fin (m + 1) → Int :=
      fun i j => B' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    change -detInt B'' = powNegOne (m + 1) * hankelDet f 3 m
    rw [detInt_leading_one B''
      (by
        have heq1 : (⟨1, by omega⟩ : Fin (m + 2)) = c1 := Fin.ext rfl
        simp [B'', B', B, Perm.swap, heq1, c0])
      (fun i => by
        have heq1 : (⟨1, by omega⟩ : Fin (m + 2)) = c1 := Fin.ext rfl
        simp [B'', B', B, Perm.swap, heq1, c0])]
    have heq : detInt (fun i j : Fin m =>
        B'' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
        detInt (fun i j : Fin m => -hankelMat f 3 m i j) := by
      apply detInt_congr; intro i j
      have hne0 : (⟨j.val + 1 + 1, by omega⟩ : Fin (m + 2)) ≠ c0 := by
        intro h; have := congrArg Fin.val h; dsimp [c0] at this; omega
      have hne1 : (⟨j.val + 1 + 1, by omega⟩ : Fin (m + 2)) ≠ c1 := by
        intro h; have := congrArg Fin.val h; dsimp [c1] at this; omega
      have hj0 : j.val + 1 + 1 ≠ 0 := by omega
      have hj1 : j.val + 1 + 1 ≠ 1 := by omega
      simp only [B'', B', B, Perm.swap, hankelMat, hne0, hne1, hj0, hj1, ↓reduceIte]
      congr 1; congr 1; omega
    rw [heq, detInt_neg, powNegOne_add, powNegOne_one]
    unfold hankelDet
    rw [Int.mul_comm (powNegOne m) (-1), Int.mul_assoc, Int.neg_one_mul]
  have hmain : hankelDet (xMul g) 0 (m + 2) = powNegOne (m + 1) * hankelDet f 3 m := by
    rw [← h1, hmat, h2, h3]
  rw [hmain, ← Int.mul_assoc, powNegOne_mul_self, Int.one_mul]

-- Lemma U4: Universal Bordered Inversion for 1 + x * f(x)
-- H_{n+2}^(0)(1 + x * f(x)) = (-1)^(n + 1) * (H_{n+1}^(1)(g) + H_n^(3)(g))
theorem hankelDet_one_add_x_inv {g f : Nat → Int} (hinv : IsPowerSeriesInv g f) (n : Nat) :
    hankelDet (oneAddX f) 0 (n + 2) =
    powNegOne (n + 1) * (hankelDet g 1 (n + 1) + hankelDet g 3 n) := by
  have hf0 := isPowerSeriesInv_f0 hinv
  let L := toeplitzLower g (n + 2)
  let B : Fin (n + 2) → Fin (n + 2) → Int := fun i j =>
    if j.val = 0 then (if i.val = 1 then g 1 + 1 else g i.val)
    else if j.val = 1 then (if i.val = 0 then 1 else 0)
    else -g (i.val + j.val - 1)
  let U : Fin (n + 2) → Fin (n + 2) → Int := fun i j =>
    if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if i.val = 1 then (if j.val = 1 then 1 else 0)
    else if j.val < 2 then 0
    else if i.val ≤ j.val then f (j.val - i.val) else 0
  have hmat : matMul L (hankelMat (oneAddX f) 0 (n + 2)) = matMul B U := by
    funext i j
    unfold matMul L B U toeplitzLower hankelMat
    have hlhs : sumInt (n + 2) (fun k => if hk : k < n + 2 then
        (if k ≤ i.val then g (i.val - k) else 0) * oneAddX f (k + j.val + 0) else 0) =
        sumInt (i.val + 1) (fun r => g r * oneAddX f (i.val + j.val - r)) := by
      have hsp := sumInt_split (i.val + 1) (n + 1 - i.val) (fun k => if hk : k < n + 2 then
        (if k ≤ i.val then g (i.val - k) else 0) * oneAddX f (k + j.val + 0) else 0)
      rw [show (i.val + 1) + (n + 1 - i.val) = n + 2 by have := i.isLt; omega] at hsp
      rw [hsp]
      have htail : sumInt (n + 1 - i.val) (fun t =>
          if hk : i.val + 1 + t < n + 2 then
            (if i.val + 1 + t ≤ i.val then g (i.val - (i.val + 1 + t)) else 0) * oneAddX f (i.val + 1 + t + j.val + 0)
          else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => 0) (fun t _ => by
          by_cases hk : i.val + 1 + t < n + 2
          · have hnot : ¬ i.val + 1 + t ≤ i.val := by omega
            simp [hk, hnot]
          · simp [hk]), sumInt_zero]
      rw [htail, Int.add_zero]
      rw [← sumInt_rev (i.val + 1) (fun r => g r * oneAddX f (i.val + j.val - r))]
      apply sumInt_congr; intro k hk
      have hkm : k < n + 2 := by have := i.isLt; omega
      have hki : k ≤ i.val := by omega
      simp only [hkm, hki, ↓reduceDIte, ↓reduceIte]
      congr 1; congr 1; omega
    rw [hlhs]
    have hshift : ∀ q (h : Nat → Int), sumInt (q + 1) h = h 0 + sumInt q (fun s => h (s + 1)) := by
      intro q h; induction q with
      | zero => simp [sumInt]
      | succ q ih => rw [sumInt, ih, sumInt]; omega
    rw [hshift (n + 1), hshift n]
    dsimp only
    by_cases hj0 : j.val = 0
    · have ht1 : (if hk : 0 + 1 < n + 2 then
          (if (0 : Nat) + 1 = 0 then if i.val = 1 then g 1 + 1 else g i.val else if (0 : Nat) + 1 = 1 then if i.val = 0 then 1 else 0 else -g (i.val + (0 + 1) - 1)) *
          (if (0 : Nat) + 1 = 0 then if j.val = 0 then 1 else 0 else if (0 : Nat) + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if 0 + 1 ≤ j.val then f (j.val - (0 + 1)) else 0)
        else 0) = 0 := by simp [hj0]
      have ht2 : sumInt n (fun s =>
          if hk : s + 1 + 1 < n + 2 then
            (if s + 1 + 1 = 0 then if i.val = 1 then g 1 + 1 else g i.val else if s + 1 + 1 = 1 then if i.val = 0 then 1 else 0 else -g (i.val + (s + 1 + 1) - 1)) *
            (if s + 1 + 1 = 0 then if j.val = 0 then 1 else 0 else if s + 1 + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if s + 1 + 1 ≤ j.val then f (j.val - (s + 1 + 1)) else 0)
          else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => 0) (fun s hs => by
          have hs2 : s + 1 + 1 < n + 2 := by omega
          simp [hs2, hj0]), sumInt_zero]
      rw [ht1, ht2, Int.add_zero, Int.add_zero]
      simp only [show 0 < n + 2 by omega, ↓reduceDIte, hj0, ↓reduceIte, Int.mul_one, Nat.add_zero]
      cases hi : i.val with
      | zero => simp [sumInt, oneAddX]
      | succ k =>
        rw [sumInt]
        have hlast : g (k + 1) * oneAddX f (k + 1 - (k + 1)) = g (k + 1) := by simp [oneAddX]
        rw [hlast]
        have hconv : sumInt (k + 1) (fun r => g r * oneAddX f (k + 1 - r)) =
            sumInt (k + 1) (fun r => g r * f (k - r)) := by
          apply sumInt_congr; intro r hr
          have hne : k + 1 - r ≠ 0 := by omega
          simp only [oneAddX, hne, ↓reduceIte]
          congr 1; congr 1; omega
        rw [hconv, hinv.2 k]
        by_cases hk0 : k = 0
        · subst hk0; simp; omega
        · simp [hk0]
    · by_cases hj1 : j.val = 1
      · have ht0 : (if hk : 0 < n + 2 then
            (if (0 : Nat) = 0 then if i.val = 1 then g 1 + 1 else g i.val else if (0 : Nat) = 1 then if i.val = 0 then 1 else 0 else -g (i.val + 0 - 1)) *
            (if (0 : Nat) = 0 then if j.val = 0 then 1 else 0 else if (0 : Nat) = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if 0 ≤ j.val then f (j.val - 0) else 0)
          else 0) = 0 := by simp [hj0]
        have ht2 : sumInt n (fun s =>
            if hk : s + 1 + 1 < n + 2 then
              (if s + 1 + 1 = 0 then if i.val = 1 then g 1 + 1 else g i.val else if s + 1 + 1 = 1 then if i.val = 0 then 1 else 0 else -g (i.val + (s + 1 + 1) - 1)) *
              (if s + 1 + 1 = 0 then if j.val = 0 then 1 else 0 else if s + 1 + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if s + 1 + 1 ≤ j.val then f (j.val - (s + 1 + 1)) else 0)
            else 0) = 0 := by
          rw [sumInt_congr (g := fun _ => 0) (fun s hs => by
            have hs2 : s + 1 + 1 < n + 2 := by omega
            simp [hs2, hj1]), sumInt_zero]
        rw [ht0, ht2, Int.zero_add, Int.add_zero]
        simp only [show 0 + 1 < n + 2 by omega, ↓reduceDIte, hj1,
          show (0 : Nat) + 1 ≠ 0 by omega, show (0 : Nat) + 1 = 1 from rfl, ↓reduceIte, Int.mul_one]
        have hconv : sumInt (i.val + 1) (fun r => g r * oneAddX f (i.val + 1 - r)) =
            sumInt (i.val + 1) (fun r => g r * f (i.val - r)) := by
          apply sumInt_congr; intro r hr
          have hne : i.val + 1 - r ≠ 0 := by omega
          simp only [oneAddX, hne, ↓reduceIte]
          congr 1; congr 1; omega
        rw [hconv, hinv.2 i.val]
      · have hj2 : ¬ j.val < 2 := by omega
        have ht0 : (if hk : 0 < n + 2 then
            (if (0 : Nat) = 0 then if i.val = 1 then g 1 + 1 else g i.val else if (0 : Nat) = 1 then if i.val = 0 then 1 else 0 else -g (i.val + 0 - 1)) *
            (if (0 : Nat) = 0 then if j.val = 0 then 1 else 0 else if (0 : Nat) = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if 0 ≤ j.val then f (j.val - 0) else 0)
          else 0) = 0 := by simp [hj0]
        have ht1 : (if hk : 0 + 1 < n + 2 then
            (if (0 : Nat) + 1 = 0 then if i.val = 1 then g 1 + 1 else g i.val else if (0 : Nat) + 1 = 1 then if i.val = 0 then 1 else 0 else -g (i.val + (0 + 1) - 1)) *
            (if (0 : Nat) + 1 = 0 then if j.val = 0 then 1 else 0 else if (0 : Nat) + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if 0 + 1 ≤ j.val then f (j.val - (0 + 1)) else 0)
          else 0) = 0 := by simp [hj1]
        rw [ht0, ht1, Int.zero_add, Int.zero_add]
        have hconv : sumInt (i.val + 1) (fun r => g r * oneAddX f (i.val + j.val - r)) =
            sumInt (i.val + 1) (fun r => g r * f (i.val + j.val - 1 - r)) := by
          apply sumInt_congr; intro r hr
          have hne : i.val + j.val - r ≠ 0 := by omega
          simp only [oneAddX, hne, ↓reduceIte]
          congr 1; congr 1; omega
        rw [hconv]
        have hrhs : sumInt n (fun s =>
            if hk : s + 1 + 1 < n + 2 then
              (if s + 1 + 1 = 0 then if i.val = 1 then g 1 + 1 else g i.val else if s + 1 + 1 = 1 then if i.val = 0 then 1 else 0 else -g (i.val + (s + 1 + 1) - 1)) *
              (if s + 1 + 1 = 0 then if j.val = 0 then 1 else 0 else if s + 1 + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if s + 1 + 1 ≤ j.val then f (j.val - (s + 1 + 1)) else 0)
            else 0) = -sumInt (j.val - 1) (fun s => g (i.val + 1 + s) * f (j.val - 2 - s)) := by
          have hsp := sumInt_split (j.val - 1) (n - (j.val - 1)) (fun s =>
            if hk : s + 1 + 1 < n + 2 then
              (if s + 1 + 1 = 0 then if i.val = 1 then g 1 + 1 else g i.val else if s + 1 + 1 = 1 then if i.val = 0 then 1 else 0 else -g (i.val + (s + 1 + 1) - 1)) *
              (if s + 1 + 1 = 0 then if j.val = 0 then 1 else 0 else if s + 1 + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if s + 1 + 1 ≤ j.val then f (j.val - (s + 1 + 1)) else 0)
            else 0)
          rw [show (j.val - 1) + (n - (j.val - 1)) = n by have := j.isLt; omega] at hsp
          rw [hsp]
          have htail : sumInt (n - (j.val - 1)) (fun t =>
              if hk : (j.val - 1) + t + 1 + 1 < n + 2 then
                (if (j.val - 1) + t + 1 + 1 = 0 then if i.val = 1 then g 1 + 1 else g i.val else if (j.val - 1) + t + 1 + 1 = 1 then if i.val = 0 then 1 else 0 else -g (i.val + ((j.val - 1) + t + 1 + 1) - 1)) *
                (if (j.val - 1) + t + 1 + 1 = 0 then if j.val = 0 then 1 else 0 else if (j.val - 1) + t + 1 + 1 = 1 then if j.val = 1 then 1 else 0 else if j.val < 2 then 0 else if (j.val - 1) + t + 1 + 1 ≤ j.val then f (j.val - ((j.val - 1) + t + 1 + 1)) else 0)
              else 0) = 0 := by
            rw [sumInt_congr (g := fun _ => 0) (fun t _ => by
              by_cases hk : (j.val - 1) + t + 1 + 1 < n + 2
              · have hnot : ¬ (j.val - 1) + t + 1 + 1 ≤ j.val := by omega
                simp [hk, hj2, hnot]
              · simp [hk]), sumInt_zero]
          rw [htail, Int.add_zero, ← sumInt_neg]
          apply sumInt_congr; intro s hs
          have hsm : s + 1 + 1 < n + 2 := by have := j.isLt; omega
          have hsj : s + 1 + 1 ≤ j.val := by omega
          have hn1 : s + 1 + 1 ≠ 1 := by omega
          simp only [hsm, hsj, Nat.succ_ne_zero, hn1, hj2, ↓reduceDIte, ↓reduceIte, Int.neg_mul]
          congr 1; congr 1
          · congr 1; omega
          · congr 1; omega
        rw [hrhs]
        have htot := hinv.2 (i.val + j.val - 1)
        have hne0 : i.val + j.val - 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte] at htot
        rw [show i.val + j.val - 1 + 1 = (i.val + 1) + (j.val - 1) by omega, sumInt_split] at htot
        have hrem : sumInt (j.val - 1) (fun s => g (i.val + 1 + s) * f (i.val + j.val - 1 - (i.val + 1 + s))) =
            sumInt (j.val - 1) (fun s => g (i.val + 1 + s) * f (j.val - 2 - s)) := by
          apply sumInt_congr; intro s _; congr 1; congr 1; omega
        rw [hrem] at htot
        omega
  have h1 : detInt (matMul L (hankelMat (oneAddX f) 0 (n + 2))) = hankelDet (oneAddX f) 0 (n + 2) :=
    detInt_unitLower_mul L (hankelMat (oneAddX f) 0 (n + 2))
      (fun i => by simp [L, toeplitzLower, hinv.1])
      (fun i j hij => by
        have hnot : ¬ j.val ≤ i.val := by omega
        simp [L, toeplitzLower, hnot])
  have h2 : detInt (matMul B U) = detInt B :=
    detInt_mul_unitUpper B U
      (fun i => by
        dsimp only [U]
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases h1 : i.val = 1
          · simp [h1]
          · have h2 : ¬ i.val < 2 := by omega
            simp [h0, h1, h2, hf0])
      (fun i j hij => by
        dsimp only [U]
        by_cases h0 : i.val = 0
        · have hj0 : j.val ≠ 0 := by omega
          simp [h0, hj0]
        · by_cases h1 : i.val = 1
          · have hj1 : j.val ≠ 1 := by omega
            simp [h1, hj1]
          · by_cases hj2 : j.val < 2
            · simp [h0, h1, hj2]
            · have hnot : ¬ i.val ≤ j.val := by omega
              simp [h0, h1, hj2, hnot])
  have h3 : detInt B = powNegOne (n + 1) * (hankelDet g 1 (n + 1) + hankelDet g 3 n) := by
    let c0 : Fin (n + 2) := ⟨0, by omega⟩
    let c1 : Fin (n + 2) := ⟨1, by omega⟩
    have hne : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
    let B' : Fin (n + 2) → Fin (n + 2) → Int := fun i j => B i ((Perm.swap c0 c1).toFun j)
    have hsw : detInt B = -detInt B' := by
      have h := detInt_swap_cols B hne
      change detInt B' = -detInt B at h; omega
    rw [hsw]
    rw [detInt_leading_one B'
      (by simp [B', B, Perm.swap, c0, c1])
      (fun i => by simp [B', B, Perm.swap, c0, c1])]
    let C : Fin (n + 1) → Fin (n + 1) → Int :=
      fun i j => B' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    let E : Fin (n + 1) → Fin (n + 1) → Int :=
      fun i j => if i.val = 0 ∧ j.val = 0 then hankelMat g 1 (n + 1) i j + 1 else hankelMat g 1 (n + 1) i j
    have hC_E : detInt C = -powNegOne (n + 1) * detInt E := by
      have hnegE : detInt (fun i j => -E i j) = powNegOne (n + 1) * detInt E := detInt_neg E
      have hcol : detInt C = (-1) * detInt (fun i j => -E i j) := by
        rw [← detInt_col_scale (fun i j => -E i j) ⟨0, Nat.zero_lt_succ n⟩ (-1)]
        apply detInt_congr; intro i j
        by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hj0
          subst hj_eq
          have heq1 : (⟨1, by omega⟩ : Fin (n + 2)) = c1 := Fin.ext rfl
          simp only [C, B', B, Perm.swap, heq1, c0, E, hankelMat, ↓reduceIte]
          have hne_10 : c1 ≠ ⟨0, by omega⟩ := hne.symm
          simp only [hne_10, ↓reduceIte]
          by_cases hi0 : i.val = 0
          · simp only [hi0, Nat.zero_add, Nat.add_zero, and_self, ↓reduceIte,
              Int.mul_neg, Int.neg_mul, Int.one_mul, Int.neg_neg]
          · have hi1 : i.val + 1 ≠ 1 := by omega
            simp only [hi0, hi1, false_and, Nat.add_zero, ↓reduceIte,
              Int.mul_neg, Int.neg_mul, Int.one_mul, Int.neg_neg]
        · have hj_ne : j ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun h => hj0 (congrArg Fin.val h)
          have hne0 : (⟨j.val + 1, by omega⟩ : Fin (n + 2)) ≠ c0 := by
            intro h; have := congrArg Fin.val h; dsimp [c0] at this; omega
          have hne1 : (⟨j.val + 1, by omega⟩ : Fin (n + 2)) ≠ c1 := by
            intro h; have := congrArg Fin.val h; dsimp [c1] at this; omega
          have hj1 : j.val + 1 ≠ 1 := by omega
          simp only [C, B', B, Perm.swap, hne0, hne1, hj_ne, hj0, hj1, Nat.succ_ne_zero,
            E, hankelMat, and_false, ↓reduceIte]
          congr 1; congr 1; omega
      rw [hcol, hnegE, ← Int.mul_assoc, Int.neg_one_mul]
    rw [hC_E]
    have hE : detInt E = hankelDet g 1 (n + 1) + hankelDet g 3 n := by
      unfold E
      rw [detInt_add_topLeft (hankelMat g 1 (n + 1)) 1, Int.one_mul]
      unfold hankelDet
      congr 1
      apply detInt_congr; intro i j
      simp only [hankelMat]; congr 1; omega
    rw [hE, Int.neg_mul, Int.neg_neg]
  rw [← h1, hmat, h2, h3]


-- ============================================================================
-- Section 8: OEIS A005811 (Binary Runs), A037834 (Bit Transitions), and
--            Universal Even-Odd Rank-1 Hankel Reduction
-- ============================================================================

-- OEIS A005811: number of maximal runs of identical bits in binary n (a005811 0 = 0)
def a005811 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    a005811 ((n + 2) / 2) + if (n + 2) % 2 = ((n + 2) / 2) % 2 then 0 else 1
termination_by n => n
decreasing_by omega

-- OEIS A037834: number of bit transitions in binary n (a037834 n = max(0, a005811 n - 1))
def a037834 (n : Nat) : Nat :=
  a005811 n - 1

theorem a005811_zero : a005811 0 = 0 := by rw [a005811]
theorem a005811_one : a005811 1 = 1 := by rw [a005811]
theorem a037834_zero : a037834 0 = 0 := by simp [a037834, a005811_zero]
theorem a037834_one : a037834 1 = 0 := by simp [a037834, a005811_one]

theorem a005811_two_mul {q : Nat} (hq : 1 ≤ q) :
    a005811 (2 * q) = a005811 q + if q % 2 = 0 then 0 else 1 := by
  have h2q : 2 * q = (2 * q - 2) + 2 := by omega
  rw [h2q, a005811]
  have hdiv : ((2 * q - 2) + 2) / 2 = q := by omega
  have hmod : ((2 * q - 2) + 2) % 2 = 0 := by omega
  rw [hdiv, hmod]
  by_cases hq2 : q % 2 = 0
  · simp [hq2]
  · have hne : (0 : Nat) ≠ q % 2 := by omega
    simp [hq2, hne]

theorem a005811_two_mul_add_one {q : Nat} (hq : 1 ≤ q) :
    a005811 (2 * q + 1) = a005811 q + if q % 2 = 0 then 1 else 0 := by
  have h2q : 2 * q + 1 = (2 * q - 1) + 2 := by omega
  rw [h2q, a005811]
  have hdiv : ((2 * q - 1) + 2) / 2 = q := by omega
  have hmod : ((2 * q - 1) + 2) % 2 = 1 := by omega
  rw [hdiv, hmod]
  by_cases hq2 : q % 2 = 0
  · simp [hq2]
  · have hq1 : q % 2 = 1 := by omega
    simp [hq1]

theorem a005811_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ a005811 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => rw [a005811_one]; omega
    | k + 2 =>
      rw [a005811]
      have hhalf : 1 ≤ (k + 2) / 2 := by omega
      have hlt : (k + 2) / 2 < k + 2 := by omega
      have := ih ((k + 2) / 2) hlt hhalf
      omega

theorem a037834_add_one {n : Nat} (hn : 1 ≤ n) : a037834 n + 1 = a005811 n := by
  unfold a037834
  have := a005811_pos hn
  omega

theorem a037834_two_mul {q : Nat} (hq : 1 ≤ q) :
    a037834 (2 * q) = a037834 q + if q % 2 = 0 then 0 else 1 := by
  unfold a037834
  rw [a005811_two_mul hq]
  have := a005811_pos hq
  split <;> omega

theorem a037834_two_mul_add_one {q : Nat} (hq : 1 ≤ q) :
    a037834 (2 * q + 1) = a037834 q + if q % 2 = 0 then 1 else 0 := by
  unfold a037834
  rw [a005811_two_mul_add_one hq]
  have := a005811_pos hq
  split <;> omega

theorem int_ofNat_add (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by omega

theorem natAbs_powNegOne_mul (k v : Nat) :
    (powNegOne k * (v : Int)).natAbs = v := by
  unfold powNegOne
  split
  · simp
  · simp

theorem hankelDet_one (a : Nat → Int) (s : Nat) :
    hankelDet a s 1 = a s := by
  unfold hankelDet
  have h1 : detInt (hankelMat a s 1) =
      a s * detInt (fun i j : Fin 0 => hankelMat a s 1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) :=
    detInt_leading_entry (hankelMat a s 1) (a s)
      (by simp [hankelMat])
      (fun i => Fin.elim0 i)
  have h0 : detInt (fun i j : Fin 0 => hankelMat a s 1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = 1 := rfl
  rw [h1, h0, Int.mul_one]

theorem hankelDet_zero (a : Nat → Int) (s : Nat) :
    hankelDet a s 0 = 1 := rfl

-- Universal Even-Odd Rank-1 Hankel Reduction:
-- If a(2k) = e(k) and a(2k+1) = s * δ_{k,0}, then
-- H_{(p+1)+(q+1)}^(0)(a) = H_{p+1}^(0)(e) * H_{q+1}^(1)(e) - s^2 * H_p^(2)(e) * H_q^(3)(e)
theorem hankelDet_evenOdd_rank1 {a e : Nat → Int} {s : Int} {p q : Nat}
    (hq : q ≤ p) (hp : p ≤ q + 1)
    (heven : ∀ k, a (2 * k) = e k)
    (hodd : ∀ k, a (2 * k + 1) = if k = 0 then s else 0) :
    hankelDet a 0 ((p + 1) + (q + 1)) =
      hankelDet e 0 (p + 1) * hankelDet e 1 (q + 1) -
      s * s * hankelDet e 2 p * hankelDet e 3 q := by
  let π := evenOddPerm (p + 1) (q + 1) (by omega) (by omega)
  let M : Fin ((p + 1) + (q + 1)) → Fin ((p + 1) + (q + 1)) → Int :=
    fun i j => hankelMat a 0 ((p + 1) + (q + 1)) (π.toFun i) (π.toFun j)
  have hconj : hankelDet a 0 ((p + 1) + (q + 1)) = detInt M := by
    unfold hankelDet
    rw [← detInt_conj (hankelMat a 0 ((p + 1) + (q + 1))) π]
  rw [hconj]
  have htr : ∀ (i : Fin (p + 1)) (j : Fin (q + 1)),
      M ⟨i.val, by omega⟩ ⟨(p + 1) + j.val, by omega⟩ =
        if i.val = 0 ∧ j.val = 0 then s else 0 := by
    intro i j
    have hi : i.val < p + 1 := i.isLt
    have hj : ¬ (p + 1) + j.val < p + 1 := by omega
    simp only [M, hankelMat, π, evenOddPerm, hi, hj, ↓reduceDIte, Nat.add_zero]
    rw [show 2 * i.val + (2 * ((p + 1) + j.val - (p + 1)) + 1) = 2 * (i.val + j.val) + 1 by omega]
    rw [hodd (i.val + j.val)]
    by_cases h0 : i.val = 0 ∧ j.val = 0
    · simp [h0]
    · have hsum : i.val + j.val ≠ 0 := by omega
      simp only [h0, hsum, ↓reduceIte]
  have hbl : ∀ (i : Fin (q + 1)) (j : Fin (p + 1)),
      M ⟨(p + 1) + i.val, by omega⟩ ⟨j.val, by omega⟩ =
        if i.val = 0 ∧ j.val = 0 then s else 0 := by
    intro i j
    have hi : ¬ (p + 1) + i.val < p + 1 := by omega
    have hj : j.val < p + 1 := j.isLt
    simp only [M, hankelMat, π, evenOddPerm, hi, hj, ↓reduceDIte, Nat.add_zero]
    rw [show 2 * ((p + 1) + i.val - (p + 1)) + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 by omega]
    rw [hodd (i.val + j.val)]
    by_cases h0 : i.val = 0 ∧ j.val = 0
    · simp [h0]
    · have hsum : i.val + j.val ≠ 0 := by omega
      simp only [h0, hsum, ↓reduceIte]
  rw [detInt_rank1_offDiag M s htr hbl]
  have hA : detInt (fun i j : Fin (p + 1) => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = hankelDet e 0 (p + 1) := by
    unfold hankelDet; apply detInt_congr; intro i j
    simp only [M, hankelMat, π, evenOddPerm, i.isLt, j.isLt, ↓reduceDIte, Nat.add_zero]
    rw [show 2 * i.val + 2 * j.val = 2 * (i.val + j.val) by omega, heven]
  have hB : detInt (fun i j : Fin (q + 1) => M ⟨(p + 1) + i.val, by omega⟩ ⟨(p + 1) + j.val, by omega⟩) = hankelDet e 1 (q + 1) := by
    unfold hankelDet; apply detInt_congr; intro i j
    have hi : ¬ (p + 1) + i.val < p + 1 := by omega
    have hj : ¬ (p + 1) + j.val < p + 1 := by omega
    simp only [M, hankelMat, π, evenOddPerm, hi, hj, ↓reduceDIte, Nat.add_zero]
    rw [show 2 * ((p + 1) + i.val - (p + 1)) + 1 + (2 * ((p + 1) + j.val - (p + 1)) + 1) =
      2 * (i.val + j.val + 1) by omega, heven]
  have hA' : detInt (fun i j : Fin p => M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) = hankelDet e 2 p := by
    unfold hankelDet; apply detInt_congr; intro i j
    have hi : i.val + 1 < p + 1 := by omega
    have hj : j.val + 1 < p + 1 := by omega
    simp only [M, hankelMat, π, evenOddPerm, hi, hj, ↓reduceDIte, Nat.add_zero]
    rw [show 2 * (i.val + 1) + 2 * (j.val + 1) = 2 * (i.val + j.val + 2) by omega, heven]
  have hB' : detInt (fun i j : Fin q => M ⟨(p + 1) + (i.val + 1), by omega⟩ ⟨(p + 1) + (j.val + 1), by omega⟩) = hankelDet e 3 q := by
    unfold hankelDet; apply detInt_congr; intro i j
    have hi : ¬ (p + 1) + (i.val + 1) < p + 1 := by omega
    have hj : ¬ (p + 1) + (j.val + 1) < p + 1 := by omega
    simp only [M, hankelMat, π, evenOddPerm, hi, hj, ↓reduceDIte, Nat.add_zero]
    rw [show 2 * ((p + 1) + (i.val + 1) - (p + 1)) + 1 + (2 * ((p + 1) + (j.val + 1) - (p + 1)) + 1) =
      2 * (i.val + j.val + 3) by omega, heven]
  rw [hA, hB, hA', hB']

theorem hankelDet_oneAddX_shift (a : Nat → Int) (s m : Nat) :
    hankelDet (oneAddX a) (s + 1) m = hankelDet a s m := by
  unfold hankelDet; apply detInt_congr; intro i j
  simp only [hankelMat, oneAddX, show i.val + j.val + (s + 1) ≠ 0 by omega, ↓reduceIte]
  rfl

-- ============================================================================
-- Section 9: Exact Closed Form for H_m^(0)(1 + x r(x)) and Barry Conjecture 4
-- ============================================================================

def gRueppel : Nat → Int := oneAddX rueppel

theorem gRueppel_zero : gRueppel 0 = 1 := rfl

theorem gRueppel_two_mul (k : Nat) : gRueppel (2 * k) = gRueppel k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [gRueppel, oneAddX, show 2 * (k + 1) ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte]
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, rueppel_two_mul_add_one]
    rfl

theorem gRueppel_two_mul_add_one (k : Nat) :
    gRueppel (2 * k + 1) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [gRueppel, oneAddX, rueppel_zero]
  | succ k =>
    simp only [gRueppel, oneAddX, Nat.succ_ne_zero, ↓reduceIte]
    rw [show 2 * (k + 1) + 1 - 1 = 2 * k + 2 by omega, rueppel_two_mul_succ]

-- Exact signed closed form for H_m^(0)(1 + x r(x)) for all m ≥ 2
theorem rueppel_H0_one_add_xr (m : Nat) (hm : 2 ≤ m) :
    hankelDet gRueppel 0 m =
      powNegOne (1 + m * (m - 1) / 2 + runsOfOnes (m - 1)) * (a037834 (m - 1) : Int) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm2 : m = 2
    · subst hm2
      have hsplit := hankelDet_evenOdd_rank1 (a := gRueppel) (e := gRueppel) (s := 1) (p := 0) (q := 0)
        (by omega) (by omega) gRueppel_two_mul gRueppel_two_mul_add_one
      rw [show (0 + 1) + (0 + 1) = 2 by omega] at hsplit
      rw [hsplit, hankelDet_one, hankelDet_one, hankelDet_zero, hankelDet_zero]
      simp [gRueppel, oneAddX, rueppel_zero, a037834_one]
    · let p := (m - 1) / 2
      let q := (m - 2) / 2
      have hpq : (p + 1) + (q + 1) = m := by omega
      have hsplit := hankelDet_evenOdd_rank1 (a := gRueppel) (e := gRueppel) (s := 1) (p := p) (q := q)
        (by omega) (by omega) gRueppel_two_mul gRueppel_two_mul_add_one
      rw [hpq, Int.one_mul, Int.one_mul] at hsplit
      rw [hsplit]
      have hg1 : hankelDet gRueppel 1 (q + 1) = hankelDet rueppel 0 (q + 1) :=
        hankelDet_oneAddX_shift rueppel 0 (q + 1)
      have hg2 : hankelDet gRueppel 2 p = hankelDet rueppel 1 p :=
        hankelDet_oneAddX_shift rueppel 1 p
      have hg3 : hankelDet gRueppel 3 q = hankelDet rueppel 2 q :=
        hankelDet_oneAddX_shift rueppel 2 q
      rw [hg1, hg2, hg3]
      rw [rueppel_H0_exact (q + 1), rueppel_H1_exact p, rueppel_H2_exact q]
      have hp_ge2 : 2 ≤ p + 1 := by omega
      have hp_lt : p + 1 < m := by omega
      rw [ih (p + 1) hp_lt hp_ge2]
      simp only [Nat.add_sub_cancel]
      let k := (m - 2) / 4
      have hmod : (m - 2) % 4 = 0 ∨ (m - 2) % 4 = 1 ∨ (m - 2) % 4 = 2 ∨ (m - 2) % 4 = 3 := by omega
      rcases hmod with hr0 | hr1 | hr2 | hr3
      · have hmv : m = 4 * k + 2 := by omega
        have hkpos : 1 ≤ k := by omega
        have hpv : p = 2 * k := by omega
        have hqv : q = 2 * k := by omega
        rw [hpv, hqv, hmv]
        have hqev : (2 * k) % 2 = 0 := by omega
        simp only [hqev, ↓reduceIte]
        have hsub : 4 * k + 2 - 1 = 2 * (2 * k) + 1 := by omega
        have ha34 : a037834 (4 * k + 2 - 1) = a037834 (2 * k) + 1 := by
          rw [hsub, a037834_two_mul_add_one (by omega)]
          simp [hqev]
        have hro : runsOfOnes (4 * k + 2 - 1) = runsOfOnes (2 * k) + 1 := by
          rw [hsub, runsOfOnes_two_mul_add_one]
          simp [hqev]
        have ht_p : (2 * k + 1) * (2 * k) / 2 = (2 * k + 1) * k := mul_two_right_div_two (2 * k + 1) k
        have ht_q : (2 * k) * (2 * k + 1) / 2 = k * (2 * k + 1) := mul_two_div_two k (2 * k + 1)
        have ht_m : (4 * k + 2) * (4 * k + 2 - 1) / 2 = (2 * k + 1) * (4 * k + 1) := by
          rw [show 4 * k + 2 = 2 * (2 * k + 1) by omega, show 2 * (2 * k + 1) - 1 = 4 * k + 1 by omega,
            mul_two_div_two]
        have hpar_t1 : ((2 * k + 1) * k) % 2 = k % 2 := by
          rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod]
        have hpar_t2 : (k * (2 * k + 1)) % 2 = k % 2 := by
          rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
        have hpar_tm : ((2 * k + 1) * (4 * k + 1)) % 2 = 1 := by
          rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, show (4 * k + 1) % 2 = 1 by omega]
        have hqdiv1 : (2 * k + 1) / 2 = k := by omega
        have hqdiv2 : (2 * k) / 2 = k := by omega
        rw [hqdiv1, hqdiv2, ht_p, ht_q, ht_m, hro, ha34]
        have hE1 : powNegOne (1 + (2 * k + 1) * k + runsOfOnes (2 * k)) * powNegOne k =
            powNegOne (1 + (2 * k + 1) * (4 * k + 1) + (runsOfOnes (2 * k) + 1)) := by
          rw [← powNegOne_add]; apply powNegOne_mod2; omega
        have hE2 : -(powNegOne (k * (2 * k + 1) + runsOfOnes (2 * k)) * powNegOne k) =
            powNegOne (1 + (2 * k + 1) * (4 * k + 1) + (runsOfOnes (2 * k) + 1)) := by
          rw [← powNegOne_add, ← Int.neg_one_mul, ← powNegOne_one, ← powNegOne_add]
          apply powNegOne_mod2; omega
        rw [Int.mul_right_comm, hE1, Int.sub_eq_add_neg, hE2, int_ofNat_add,
          Int.mul_add, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
      · have hmv : m = 4 * k + 3 := by omega
        have hpv : p = 2 * k + 1 := by omega
        have hqv : q = 2 * k := by omega
        rw [hpv, hqv, hmv]
        have hqev : (2 * k) % 2 = 0 := by omega
        simp only [hqev, ↓reduceIte]
        have hsub : 4 * k + 3 - 1 = 2 * (2 * k + 1) := by omega
        have ha34 : a037834 (4 * k + 3 - 1) = a037834 (2 * k + 1) + 1 := by
          rw [hsub, a037834_two_mul (by omega)]
          simp
        have hro : runsOfOnes (4 * k + 3 - 1) = runsOfOnes (2 * k + 1) := by
          rw [hsub, runsOfOnes_two_mul]
        have ht_p : (2 * k + 1 + 1) * (2 * k + 1) / 2 = (k + 1) * (2 * k + 1) := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, mul_two_div_two]
        have ht_p2 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, mul_two_right_div_two]
        have ht_m : (4 * k + 3) * (4 * k + 3 - 1) / 2 = (4 * k + 3) * (2 * k + 1) := by
          rw [show 4 * k + 3 - 1 = 2 * (2 * k + 1) by omega, mul_two_right_div_two]
        have hpar_t1 : ((k + 1) * (2 * k + 1)) % 2 = (k + 1) % 2 := by
          rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
        have hpar_t2 : ((2 * k + 1) * (k + 1)) % 2 = (k + 1) % 2 := by
          rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod]
        have hpar_tm : ((4 * k + 3) * (2 * k + 1)) % 2 = 1 := by
          rw [Nat.mul_mod, show (4 * k + 3) % 2 = 1 by omega, show (2 * k + 1) % 2 = 1 by omega]
        have hqdiv1 : (2 * k + 1) / 2 = k := by omega
        have hqdiv2 : (2 * k) / 2 = k := by omega
        rw [hqdiv1, hqdiv2, ht_p, ht_p2, ht_m, hro, ha34]
        have hE1 : powNegOne (1 + (k + 1) * (2 * k + 1) + runsOfOnes (2 * k + 1)) * powNegOne k =
            powNegOne (1 + (4 * k + 3) * (2 * k + 1) + runsOfOnes (2 * k + 1)) := by
          rw [← powNegOne_add]; apply powNegOne_mod2; omega
        have hE2 : -(powNegOne ((2 * k + 1) * (k + 1) + runsOfOnes (2 * k + 1)) * powNegOne k) =
            powNegOne (1 + (4 * k + 3) * (2 * k + 1) + runsOfOnes (2 * k + 1)) := by
          rw [← powNegOne_add, ← Int.neg_one_mul, ← powNegOne_one, ← powNegOne_add]
          apply powNegOne_mod2; omega
        rw [Int.mul_right_comm, hE1, Int.sub_eq_add_neg, hE2, int_ofNat_add,
          Int.mul_add, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
      · have hmv : m = 4 * k + 4 := by omega
        have hpv : p = 2 * k + 1 := by omega
        have hqv : q = 2 * k + 1 := by omega
        rw [hpv, hqv, hmv]
        have hqod : ¬ (2 * k + 1) % 2 = 0 := by omega
        simp only [hqod, ↓reduceIte, Int.mul_zero, Int.sub_zero]
        have hsub : 4 * k + 4 - 1 = 2 * (2 * k + 1) + 1 := by omega
        have ha34 : a037834 (4 * k + 4 - 1) = a037834 (2 * k + 1) := by
          rw [hsub, a037834_two_mul_add_one (by omega)]
          simp
        have hro : runsOfOnes (4 * k + 4 - 1) = runsOfOnes (2 * k + 1) := by
          rw [hsub, runsOfOnes_two_mul_add_one]
          simp
        have ht_p : (2 * k + 1 + 1) * (2 * k + 1) / 2 = (k + 1) * (2 * k + 1) := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, mul_two_div_two]
        have ht_m : (4 * k + 4) * (4 * k + 4 - 1) / 2 = (2 * k + 2) * (4 * k + 3) := by
          rw [show 4 * k + 4 = 2 * (2 * k + 2) by omega, show 2 * (2 * k + 2) - 1 = 4 * k + 3 by omega,
            mul_two_div_two]
        have hpar_t1 : ((k + 1) * (2 * k + 1)) % 2 = (k + 1) % 2 := by
          rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
        have hpar_tm : ((2 * k + 2) * (4 * k + 3)) % 2 = 0 := by
          rw [Nat.mul_mod, show (2 * k + 2) % 2 = 0 by omega]; simp
        have hqdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        rw [hqdiv1, ht_p, ht_m, hro, ha34, Int.mul_right_comm, ← powNegOne_add]
        congr 1; apply powNegOne_mod2; omega
      · have hmv : m = 4 * k + 5 := by omega
        have hpv : p = 2 * k + 2 := by omega
        have hqv : q = 2 * k + 1 := by omega
        rw [hpv, hqv, hmv]
        have hqod : ¬ (2 * k + 1) % 2 = 0 := by omega
        simp only [hqod, ↓reduceIte, Int.mul_zero, Int.sub_zero]
        have hsub : 4 * k + 5 - 1 = 2 * (2 * k + 2) := by omega
        have hpe : (2 * k + 2) % 2 = 0 := by omega
        have ha34 : a037834 (4 * k + 5 - 1) = a037834 (2 * k + 2) := by
          rw [hsub, a037834_two_mul (by omega)]
          simp [hpe]
        have hro : runsOfOnes (4 * k + 5 - 1) = runsOfOnes (2 * k + 2) := by
          rw [hsub, runsOfOnes_two_mul]
        have ht_p : (2 * k + 2 + 1) * (2 * k + 2) / 2 = (2 * k + 3) * (k + 1) := by
          rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega, show 2 * k + 2 = 2 * (k + 1) by omega,
            mul_two_right_div_two]
        have ht_m : (4 * k + 5) * (4 * k + 5 - 1) / 2 = (4 * k + 5) * (2 * k + 2) := by
          rw [show 4 * k + 5 - 1 = 2 * (2 * k + 2) by omega, mul_two_right_div_two]
        have hpar_t1 : ((2 * k + 3) * (k + 1)) % 2 = (k + 1) % 2 := by
          rw [Nat.mul_mod, show (2 * k + 3) % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod]
        have hpar_tm : ((4 * k + 5) * (2 * k + 2)) % 2 = 0 := by
          rw [Nat.mul_mod, show (2 * k + 2) % 2 = 0 by omega]; simp
        have hqdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        rw [hqdiv1, ht_p, ht_m, hro, ha34, Int.mul_right_comm, ← powNegOne_add]
        congr 1; apply powNegOne_mod2; omega

-- Barry Conjecture 4 sequence: 1 + sgn * x + x^2 * r(x^2) (sgn = -1 for Conj 4; works for sgn = ±1!)
def barrySeq4 (sgn : Int) (n : Nat) : Int :=
  if n = 0 then 1
  else if n = 1 then sgn
  else if n % 2 = 0 then rueppel (n / 2 - 1)
  else 0

theorem barrySeq4_two_mul (sgn : Int) (k : Nat) :
    barrySeq4 sgn (2 * k) = gRueppel k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h0 : 2 * (k + 1) ≠ 0 := by omega
    have h1 : 2 * (k + 1) ≠ 1 := by omega
    have hev : (2 * (k + 1)) % 2 = 0 := by omega
    simp only [barrySeq4, gRueppel, oneAddX, h0, h1, hev, Nat.succ_ne_zero, ↓reduceIte]
    congr 1; omega

theorem barrySeq4_two_mul_add_one (sgn : Int) (k : Nat) :
    barrySeq4 sgn (2 * k + 1) = if k = 0 then sgn else 0 := by
  cases k with
  | zero => simp [barrySeq4]
  | succ k =>
    have h0 : 2 * (k + 1) + 1 ≠ 0 := by omega
    have h1 : 2 * (k + 1) + 1 ≠ 1 := by omega
    have hod : ¬ (2 * (k + 1) + 1) % 2 = 0 := by omega
    simp only [barrySeq4, h0, h1, hod, Nat.succ_ne_zero, ↓reduceIte]

theorem barry_conjecture_4_signed (sgn : Int) (hsgn : sgn * sgn = 1) (n : Nat) (hn : 1 ≤ n) :
    hankelDet (barrySeq4 sgn) 0 (n + 1) =
      powNegOne (1 + n * (n + 1) / 2 + runsOfOnes n) * (a037834 n : Int) := by
  let p := n / 2
  let q := (n - 1) / 2
  have hpq : (p + 1) + (q + 1) = n + 1 := by omega
  have h1 := hankelDet_evenOdd_rank1 (a := barrySeq4 sgn) (e := gRueppel) (s := sgn) (p := p) (q := q)
    (by omega) (by omega) (barrySeq4_two_mul sgn) (barrySeq4_two_mul_add_one sgn)
  have h2 := hankelDet_evenOdd_rank1 (a := gRueppel) (e := gRueppel) (s := 1) (p := p) (q := q)
    (by omega) (by omega) gRueppel_two_mul gRueppel_two_mul_add_one
  rw [hpq, hsgn, Int.one_mul] at h1
  rw [hpq, Int.one_mul, Int.one_mul] at h2
  rw [h1, ← h2, rueppel_H0_one_add_xr (n + 1) (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [Nat.mul_comm (n + 1) n]

theorem barry_conjecture_4_zero (sgn : Int) :
    hankelDet (barrySeq4 sgn) 0 1 = 1 := by
  rw [hankelDet_one]; rfl

theorem barry_conjecture_4 (n : Nat) (hn : 1 ≤ n) :
    (hankelDet (barrySeq4 (-1)) 0 (n + 1)).natAbs = a037834 n := by
  rw [barry_conjecture_4_signed (-1) rfl n hn, natAbs_powNegOne_mul]

-- ============================================================================
-- Section 10: Exact Closed Form for H_m^(3)(1/r) and Barry Conjecture 13
-- ============================================================================

-- Exact signed closed form for H_m^(3)(c) where c = 1/r(x)
theorem rueppel_H3_inv {c : Nat → Int} (hinv : IsPowerSeriesInv rueppel c) (m : Nat) :
    hankelDet c 3 m =
      powNegOne (m + (m + 1) * (m + 2) / 2 + runsOfOnes (m + 1)) * (a005811 (m + 1) : Int) := by
  rw [hankelDet_inv_shift3 hinv m]
  have htop : hankelDet (xMul rueppel) 0 (m + 2) =
      hankelDet gRueppel 0 (m + 2) - hankelDet rueppel 1 (m + 1) := by
    have hmat : hankelMat (xMul rueppel) 0 (m + 2) =
        fun i j => if i.val = 0 ∧ j.val = 0 then hankelMat gRueppel 0 (m + 2) i j + (-1)
                   else hankelMat gRueppel 0 (m + 2) i j := by
      funext i j
      by_cases h0 : i.val = 0 ∧ j.val = 0
      · simp [h0, hankelMat, xMul, gRueppel, oneAddX]
      · have hs : i.val + j.val + 0 ≠ 0 := by omega
        simp only [h0, ↓reduceIte, hankelMat, xMul, gRueppel, oneAddX, hs]
    unfold hankelDet
    rw [hmat, detInt_add_topLeft (hankelMat gRueppel 0 (m + 2)) (-1)]
    rw [Int.neg_one_mul, ← Int.sub_eq_add_neg]
    congr 1
    apply detInt_congr; intro i j
    simp only [hankelMat, gRueppel, oneAddX, show i.val + 1 + (j.val + 1) + 0 ≠ 0 by omega, ↓reduceIte]
    congr 1; omega
  rw [htop, rueppel_H0_one_add_xr (m + 2) (by omega), rueppel_H1_exact (m + 1)]
  simp only [show m + 2 - 1 = m + 1 by omega]
  have hcomm : (m + 2) * (m + 1) = (m + 1) * (m + 2) := Nat.mul_comm _ _
  rw [hcomm, Int.sub_eq_add_neg]
  have hneg : -powNegOne ((m + 1) * (m + 2) / 2 + runsOfOnes (m + 1)) =
      powNegOne (1 + (m + 1) * (m + 2) / 2 + runsOfOnes (m + 1)) := by
    rw [← Int.neg_one_mul, ← powNegOne_one, ← powNegOne_add]; congr 1; omega
  rw [hneg]
  have hsum : powNegOne (1 + (m + 1) * (m + 2) / 2 + runsOfOnes (m + 1)) * (a037834 (m + 1) : Int) +
      powNegOne (1 + (m + 1) * (m + 2) / 2 + runsOfOnes (m + 1)) =
      powNegOne (1 + (m + 1) * (m + 2) / 2 + runsOfOnes (m + 1)) * (a005811 (m + 1) : Int) := by
    rw [← a037834_add_one (by omega), int_ofNat_add, Int.mul_add, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
  rw [hsum, ← Int.mul_assoc, ← powNegOne_add]
  congr 1; apply powNegOne_mod2; omega

-- Adding x to a formal power series: (addX a)(x) = x + a(x)
def addX (a : Nat → Int) (n : Nat) : Int :=
  if n = 1 then a 1 + 1 else a n

-- Barry Conjecture 13 (general IsPowerSeriesInv form): x + 1/r(x^2)
theorem barry_conjecture_13_signed_general {invRx2 : Nat → Int}
    (hinv : IsPowerSeriesInv (evenExpand rueppel) invRx2) (n : Nat) :
    hankelDet (addX invRx2) 0 (n + 1) =
      powNegOne (n + (n + 1) * (n + 2) / 2 + runsOfOnes (n + 1)) * (a005811 (n + 1) : Int) := by
  let c := seriesInv rueppel
  have hc : IsPowerSeriesInv rueppel c := seriesInv_isPowerSeriesInv rueppel rueppel_zero
  have heq_inv : ∀ k, invRx2 k = evenExpand c k :=
    IsPowerSeriesInv.unique hinv (isPowerSeriesInv_evenExpand hc)
  have heven : ∀ k, addX invRx2 (2 * k) = c k := by
    intro k
    have hne1 : 2 * k ≠ 1 := by omega
    have hev : (2 * k) % 2 = 0 := by omega
    simp only [addX, hne1, ↓reduceIte, heq_inv, evenExpand, hev]
    congr 1; omega
  have hodd : ∀ k, addX invRx2 (2 * k + 1) = if k = 0 then 1 else 0 := by
    intro k
    have hod : ¬ (2 * k + 1) % 2 = 0 := by omega
    cases k with
    | zero => simp [addX, heq_inv, evenExpand]
    | succ k =>
      have hne1 : 2 * (k + 1) + 1 ≠ 1 := by omega
      simp only [addX, hne1, heq_inv, evenExpand, hod, Nat.succ_ne_zero, ↓reduceIte]
  cases n with
  | zero =>
    rw [hankelDet_one, show (0 : Nat) = 2 * 0 from rfl, heven 0, isPowerSeriesInv_f0 hc]
    have hro1 : runsOfOnes 1 = 1 := by
      rw [show (1 : Nat) = 2 * 0 + 1 by omega, runsOfOnes_two_mul_add_one, runsOfOnes_zero]; simp
    rw [a005811_one, hro1]; rfl
  | succ n' =>
    let p := (n' + 1) / 2
    let q := n' / 2
    have hpq : (p + 1) + (q + 1) = n' + 1 + 1 := by omega
    have hsplit := hankelDet_evenOdd_rank1 (a := addX invRx2) (e := c) (s := 1) (p := p) (q := q)
      (by omega) (by omega) heven hodd
    rw [hpq, Int.one_mul, Int.one_mul] at hsplit
    rw [hsplit]
    have hc0 : hankelDet c 0 (p + 1) = powNegOne p * hankelDet rueppel 2 p := hankelDet_shift0_inv hc p
    have hc1 : hankelDet c 1 (q + 1) = powNegOne (q + 1) * hankelDet rueppel 1 (q + 1) := hankelDet_shift1_inv hc (q + 1)
    have hc2 : hankelDet c 2 p = powNegOne p * hankelDet rueppel 0 (p + 1) := by
      have hs := hankelDet_shift0_inv hc.symm p
      rw [hs, ← Int.mul_assoc, powNegOne_mul_self, Int.one_mul]
    rw [hc0, hc1, hc2, rueppel_H2_exact p, rueppel_H1_exact (q + 1), rueppel_H0_exact (p + 1), rueppel_H3_inv hc q]
    let k := n' / 4
    have hmod : n' % 4 = 0 ∨ n' % 4 = 1 ∨ n' % 4 = 2 ∨ n' % 4 = 3 := by omega
    rcases hmod with hr0 | hr1 | hr2 | hr3
    · have hnv : n' = 4 * k := by omega
      have hpv : p = 2 * k := by omega
      have hqv : q = 2 * k := by omega
      rw [hpv, hqv, hnv]
      have hpev : (2 * k) % 2 = 0 := by omega
      simp only [hpev, ↓reduceIte]
      have hsub : 4 * k + 1 + 1 = 2 * (2 * k + 1) := by omega
      have ha58 : a005811 (4 * k + 1 + 1) = a005811 (2 * k + 1) + 1 := by
        rw [hsub, a005811_two_mul (by omega)]
        simp
      have hro : runsOfOnes (4 * k + 1 + 1) = runsOfOnes (2 * k + 1) := by
        rw [hsub, runsOfOnes_two_mul]
      have ht_q : (2 * k + 1) * (2 * k + 2) / 2 = (2 * k + 1) * (k + 1) := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega, mul_two_right_div_two]
      have ht_n : (4 * k + 1 + 1) * (4 * k + 1 + 2) / 2 = (2 * k + 1) * (4 * k + 3) := by
        rw [show 4 * k + 1 + 1 = 2 * (2 * k + 1) by omega, show 4 * k + 1 + 2 = 4 * k + 3 by omega,
          mul_two_div_two]
      have hpar_q : ((2 * k + 1) * (k + 1)) % 2 = (k + 1) % 2 := by
        rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod]
      have hpar_n : ((2 * k + 1) * (4 * k + 3)) % 2 = 1 := by
        rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, show (4 * k + 3) % 2 = 1 by omega]
      have hd1 : (2 * k) / 2 = k := by omega
      have hd2 : (2 * k + 1) / 2 = k := by omega
      rw [hd1, hd2, show 2 * k + 1 + 1 = 2 * k + 2 by omega, ht_q, ht_n, hro, ha58]
      have hE1 : powNegOne (2 * k) * powNegOne k *
          (powNegOne (2 * k + 1) * powNegOne ((2 * k + 1) * (k + 1) + runsOfOnes (2 * k + 1))) =
          powNegOne (4 * k + 1 + (2 * k + 1) * (4 * k + 3) + runsOfOnes (2 * k + 1)) := by
        rw [← powNegOne_add, ← powNegOne_add, ← powNegOne_add]; apply powNegOne_mod2; omega
      have hE2 : -(powNegOne (2 * k) * powNegOne k *
          powNegOne (2 * k + (2 * k + 1) * (k + 1) + runsOfOnes (2 * k + 1))) =
          powNegOne (4 * k + 1 + (2 * k + 1) * (4 * k + 3) + runsOfOnes (2 * k + 1)) := by
        rw [← powNegOne_add, ← powNegOne_add, ← Int.neg_one_mul, ← powNegOne_one, ← powNegOne_add]
        apply powNegOne_mod2; omega
      rw [hE1, ← Int.mul_assoc (powNegOne (2 * k) * powNegOne k), Int.sub_eq_add_neg,
        ← Int.neg_mul, hE2, int_ofNat_add, Int.mul_add, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, Int.add_comm]
    · have hnv : n' = 4 * k + 1 := by omega
      have hpv : p = 2 * k + 1 := by omega
      have hqv : q = 2 * k := by omega
      rw [hpv, hqv, hnv]
      have hpod : ¬ (2 * k + 1) % 2 = 0 := by omega
      simp only [hpod, ↓reduceIte, Int.mul_zero, Int.zero_mul, Int.zero_sub]
      have hsub : 4 * k + 1 + 1 + 1 = 2 * (2 * k + 1) + 1 := by omega
      have ha58 : a005811 (4 * k + 1 + 1 + 1) = a005811 (2 * k + 1) := by
        rw [hsub, a005811_two_mul_add_one (by omega)]
        simp
      have hro : runsOfOnes (4 * k + 1 + 1 + 1) = runsOfOnes (2 * k + 1) := by
        rw [hsub, runsOfOnes_two_mul_add_one]
        simp
      have ht_q : (2 * k + 1) * (2 * k + 2) / 2 = (2 * k + 1) * (k + 1) := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega, mul_two_right_div_two]
      have ht_n : (4 * k + 1 + 1 + 1) * (4 * k + 1 + 1 + 2) / 2 = (4 * k + 3) * (2 * k + 2) := by
        rw [show 4 * k + 1 + 1 + 1 = 4 * k + 3 by omega, show 4 * k + 1 + 1 + 2 = 2 * (2 * k + 2) by omega,
          mul_two_right_div_two]
      have hpar_q : ((2 * k + 1) * (k + 1)) % 2 = (k + 1) % 2 := by
        rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod]
      have hpar_n : ((4 * k + 3) * (2 * k + 2)) % 2 = 0 := by
        rw [Nat.mul_mod, show (2 * k + 2) % 2 = 0 by omega]; simp
      have hd : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [hd, ht_q, ht_n, hro, ha58, ← Int.mul_assoc, ← Int.neg_mul]
      congr 1
      rw [← powNegOne_add, ← powNegOne_add, ← Int.neg_one_mul, ← powNegOne_one, ← powNegOne_add]
      apply powNegOne_mod2; omega
    · have hnv : n' = 4 * k + 2 := by omega
      have hpv : p = 2 * k + 1 := by omega
      have hqv : q = 2 * k + 1 := by omega
      rw [hpv, hqv, hnv]
      have hpod : ¬ (2 * k + 1) % 2 = 0 := by omega
      simp only [hpod, ↓reduceIte, Int.mul_zero, Int.zero_mul, Int.zero_sub]
      have hsub : 4 * k + 2 + 1 + 1 = 2 * (2 * k + 2) := by omega
      have hqe : (2 * k + 2) % 2 = 0 := by omega
      have ha58 : a005811 (4 * k + 2 + 1 + 1) = a005811 (2 * k + 2) := by
        rw [hsub, a005811_two_mul (by omega)]
        simp [hqe]
      have hro : runsOfOnes (4 * k + 2 + 1 + 1) = runsOfOnes (2 * k + 2) := by
        rw [hsub, runsOfOnes_two_mul]
      have ht_q : (2 * k + 1 + 1) * (2 * k + 1 + 2) / 2 = (k + 1) * (2 * k + 3) := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, show 2 * k + 1 + 2 = 2 * k + 3 by omega,
          mul_two_div_two]
      have ht_n : (4 * k + 2 + 1 + 1) * (4 * k + 2 + 1 + 2) / 2 = (2 * k + 2) * (4 * k + 5) := by
        rw [show 4 * k + 2 + 1 + 1 = 2 * (2 * k + 2) by omega, show 4 * k + 2 + 1 + 2 = 4 * k + 5 by omega,
          mul_two_div_two]
      have hpar_q : ((k + 1) * (2 * k + 3)) % 2 = (k + 1) % 2 := by
        rw [Nat.mul_mod, show (2 * k + 3) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
      have hpar_n : ((2 * k + 2) * (4 * k + 5)) % 2 = 0 := by
        rw [Nat.mul_mod, show (2 * k + 2) % 2 = 0 by omega]; simp
      have hd : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [hd, ht_q, ht_n, hro, ha58, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
        ← Int.mul_assoc, ← Int.neg_mul]
      congr 1
      rw [← powNegOne_add, ← powNegOne_add, ← Int.neg_one_mul, ← powNegOne_one, ← powNegOne_add]
      apply powNegOne_mod2; omega
    · have hnv : n' = 4 * k + 3 := by omega
      have hpv : p = 2 * k + 2 := by omega
      have hqv : q = 2 * k + 1 := by omega
      rw [hpv, hqv, hnv]
      have hpev : (2 * k + 2) % 2 = 0 := by omega
      simp only [hpev, ↓reduceIte]
      have hsub : 4 * k + 3 + 1 + 1 = 2 * (2 * k + 2) + 1 := by omega
      have ha58 : a005811 (4 * k + 3 + 1 + 1) = a005811 (2 * k + 2) + 1 := by
        rw [hsub, a005811_two_mul_add_one (by omega)]
        simp [hpev]
      have hro : runsOfOnes (4 * k + 3 + 1 + 1) = runsOfOnes (2 * k + 2) + 1 := by
        rw [hsub, runsOfOnes_two_mul_add_one]
        simp [hpev]
      have ht_q : (2 * k + 1 + 1) * (2 * k + 1 + 2) / 2 = (k + 1) * (2 * k + 3) := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, show 2 * k + 1 + 2 = 2 * k + 3 by omega,
          mul_two_div_two]
      have ht_n : (4 * k + 3 + 1 + 1) * (4 * k + 3 + 1 + 2) / 2 = (4 * k + 5) * (2 * k + 3) := by
        rw [show 4 * k + 3 + 1 + 1 = 4 * k + 5 by omega, show 4 * k + 3 + 1 + 2 = 2 * (2 * k + 3) by omega,
          mul_two_right_div_two]
      have hpar_q : ((k + 1) * (2 * k + 3)) % 2 = (k + 1) % 2 := by
        rw [Nat.mul_mod, show (2 * k + 3) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
      have hpar_n : ((4 * k + 5) * (2 * k + 3)) % 2 = 1 := by
        rw [Nat.mul_mod, show (4 * k + 5) % 2 = 1 by omega, show (2 * k + 3) % 2 = 1 by omega]
      have hd1 : (2 * k + 2) / 2 = k + 1 := by omega
      have hd2 : (2 * k + 2 + 1) / 2 = k + 1 := by omega
      rw [hd1, hd2, show 2 * k + 1 + 1 + 1 = 2 * k + 1 + 2 by omega, ht_q, ht_n, hro, ha58,
        show 2 * k + 1 + 1 = 2 * k + 2 by omega]
      have hE1 : powNegOne (2 * k + 2) * powNegOne (k + 1) *
          (powNegOne (2 * k + 2) * powNegOne ((k + 1) * (2 * k + 3) + runsOfOnes (2 * k + 2))) =
          powNegOne (4 * k + 3 + 1 + (4 * k + 5) * (2 * k + 3) + (runsOfOnes (2 * k + 2) + 1)) := by
        rw [← powNegOne_add, ← powNegOne_add, ← powNegOne_add]; apply powNegOne_mod2; omega
      have hE2 : -(powNegOne (2 * k + 2) * powNegOne (k + 1) *
          powNegOne (2 * k + 1 + (k + 1) * (2 * k + 3) + runsOfOnes (2 * k + 2))) =
          powNegOne (4 * k + 3 + 1 + (4 * k + 5) * (2 * k + 3) + (runsOfOnes (2 * k + 2) + 1)) := by
        rw [← powNegOne_add, ← powNegOne_add, ← Int.neg_one_mul, ← powNegOne_one, ← powNegOne_add]
        apply powNegOne_mod2; omega
      rw [hE1, ← Int.mul_assoc (powNegOne (2 * k + 2) * powNegOne (k + 1)), Int.sub_eq_add_neg,
        ← Int.neg_mul, hE2, int_ofNat_add, Int.mul_add, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, Int.add_comm]

theorem barry_conjecture_13_signed (n : Nat) :
    hankelDet (addX (seriesInv (evenExpand rueppel))) 0 (n + 1) =
      powNegOne (n + (n + 1) * (n + 2) / 2 + runsOfOnes (n + 1)) * (a005811 (n + 1) : Int) :=
  barry_conjecture_13_signed_general
    (seriesInv_isPowerSeriesInv (evenExpand rueppel) (by simp [evenExpand, rueppel_zero])) n

theorem barry_conjecture_13 (n : Nat) :
    (hankelDet (addX (seriesInv (evenExpand rueppel))) 0 (n + 1)).natAbs = a005811 (n + 1) := by
  rw [barry_conjecture_13_signed n, natAbs_powNegOne_mul]

-- ============================================================================
-- Section 11: Exact Closed Form for H_m^(0)(1 + x a^(8)(x)) and Barry
--             Conjectures 15 & 16
-- ============================================================================

-- Exact period-4 closed form for H_m^(0)(1 + x a^(8)(x)) for all m ≥ 1:
-- H_m^(0)(1 + x a^(8)) = (-1)^(m / 2) * (if m % 2 = 0 then 2 else 1)
theorem rueppel_H0_one_add_x_a8 {a8 : Nat → Int} (hinv : IsPowerSeriesInv gRueppel a8)
    (m : Nat) (hm : 1 ≤ m) :
    hankelDet (oneAddX a8) 0 m = powNegOne (m / 2) * (if m % 2 = 0 then 2 else 1) := by
  match m with
  | 0 => omega
  | 1 =>
    rw [hankelDet_one]; rfl
  | k + 2 =>
    rw [hankelDet_one_add_x_inv hinv k]
    rw [show gRueppel = oneAddX rueppel from rfl,
        hankelDet_oneAddX_shift rueppel 0 (k + 1),
        hankelDet_oneAddX_shift rueppel 2 k,
        rueppel_H0_exact (k + 1), rueppel_H2_exact k]
    by_cases hke : k % 2 = 0
    · have hk2e : (k + 2) % 2 = 0 := by omega
      have hd1 : (k + 1) / 2 = k / 2 := by omega
      have hd2 : (k + 2) / 2 = k / 2 + 1 := by omega
      simp only [hke, hk2e, ↓reduceIte, hd1, hd2]
      rw [show powNegOne (k / 2) + powNegOne (k / 2) = powNegOne (k / 2) * 2 by omega,
        ← Int.mul_assoc, ← powNegOne_add]
      congr 1; apply powNegOne_mod2; omega
    · have hk2o : ¬ (k + 2) % 2 = 0 := by omega
      have hd1 : (k + 1) / 2 = k / 2 + 1 := by omega
      have hd2 : (k + 2) / 2 = k / 2 + 1 := by omega
      simp only [hke, hk2o, ↓reduceIte, Int.add_zero, Int.mul_one, hd1, hd2]
      rw [← powNegOne_add]
      apply powNegOne_mod2; omega

-- Barry Conjectures 15 & 16 sequence: 1 + sgn * x + x^2 / (1 + x^2 r(x^2))
def barrySeq15 (inv15 : Nat → Int) (sgn : Int) (n : Nat) : Int :=
  if n = 0 then 1
  else if n = 1 then sgn
  else inv15 (n - 2)

theorem barry_conjecture_15_16_zero (inv15 : Nat → Int) (sgn : Int) :
    hankelDet (barrySeq15 inv15 sgn) 0 1 = 1 := by
  rw [hankelDet_one]; rfl

theorem barry_conjecture_15_16_signed_general {inv15 : Nat → Int}
    (hinv15 : IsPowerSeriesInv (evenExpand gRueppel) inv15)
    (sgn : Int) (hsgn : sgn * sgn = 1) (n : Nat) (hn : 1 ≤ n) :
    hankelDet (barrySeq15 inv15 sgn) 0 (n + 1) =
      powNegOne (1 + n + (n - 1) * n / 2 + runsOfOnes (n - 1)) * (a005811 (n - 1) : Int) := by
  let a8 := seriesInv gRueppel
  have ha8 : IsPowerSeriesInv gRueppel a8 := seriesInv_isPowerSeriesInv gRueppel gRueppel_zero
  have heq_inv : ∀ k, inv15 k = evenExpand a8 k :=
    IsPowerSeriesInv.unique hinv15 (isPowerSeriesInv_evenExpand ha8)
  have heven : ∀ k, barrySeq15 inv15 sgn (2 * k) = oneAddX a8 k := by
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      have h0 : 2 * (k + 1) ≠ 0 := by omega
      have h1 : 2 * (k + 1) ≠ 1 := by omega
      have hev : (2 * (k + 1) - 2) % 2 = 0 := by omega
      simp only [barrySeq15, oneAddX, h0, h1, Nat.succ_ne_zero, ↓reduceIte, heq_inv, evenExpand, hev]
      congr 1; omega
  have hodd : ∀ k, barrySeq15 inv15 sgn (2 * k + 1) = if k = 0 then sgn else 0 := by
    intro k
    cases k with
    | zero => simp [barrySeq15]
    | succ k =>
      have h0 : 2 * (k + 1) + 1 ≠ 0 := by omega
      have h1 : 2 * (k + 1) + 1 ≠ 1 := by omega
      have hod : ¬ (2 * (k + 1) + 1 - 2) % 2 = 0 := by omega
      simp only [barrySeq15, h0, h1, heq_inv, evenExpand, hod, Nat.succ_ne_zero, ↓reduceIte]
  let p := n / 2
  let q := (n - 1) / 2
  have hpq : (p + 1) + (q + 1) = n + 1 := by omega
  have hsplit := hankelDet_evenOdd_rank1 (a := barrySeq15 inv15 sgn) (e := oneAddX a8)
    (s := sgn) (p := p) (q := q) (by omega) (by omega) heven hodd
  rw [hpq, hsgn, Int.one_mul] at hsplit
  rw [hsplit]
  rw [hankelDet_oneAddX_shift a8 0 (q + 1),
      hankelDet_oneAddX_shift a8 1 p,
      hankelDet_oneAddX_shift a8 2 q]
  have hA8_0 : hankelDet a8 0 (q + 1) = powNegOne q * hankelDet rueppel 1 q := by
    rw [hankelDet_shift0_inv ha8 q, show gRueppel = oneAddX rueppel from rfl,
        hankelDet_oneAddX_shift rueppel 1 q]
  have hA8_1 : hankelDet a8 1 p = powNegOne p * hankelDet rueppel 0 p := by
    rw [hankelDet_shift1_inv ha8 p, show gRueppel = oneAddX rueppel from rfl,
        hankelDet_oneAddX_shift rueppel 0 p]
  have hA8_2 : hankelDet a8 2 q = powNegOne q * hankelDet gRueppel 0 (q + 1) := by
    have hs := hankelDet_shift0_inv ha8.symm q
    rw [hs, ← Int.mul_assoc, powNegOne_mul_self, Int.one_mul]
  rw [rueppel_H0_one_add_x_a8 ha8 (p + 1) (by omega), hA8_0, hA8_1, hA8_2,
      rueppel_H1_exact q, rueppel_H0_exact p]
  by_cases hn1 : n = 1
  · subst hn1
    have hp0 : p = 0 := rfl
    have hq0 : q = 0 := rfl
    simp [hp0, hq0, hankelDet_one, gRueppel_zero, runsOfOnes_zero, a005811_zero, powNegOne]
  · by_cases hn2 : n = 2
    · subst hn2
      have hp1 : p = 1 := rfl
      have hq0 : q = 0 := rfl
      have hro1 : runsOfOnes 1 = 1 := by
        rw [show (1 : Nat) = 2 * 0 + 1 by omega, runsOfOnes_two_mul_add_one, runsOfOnes_zero]; simp
      simp [hp1, hq0, hankelDet_one, gRueppel_zero, runsOfOnes_zero, hro1, a005811_one, powNegOne]
    · have hq_pos : 1 ≤ q := by omega
      rw [rueppel_H0_one_add_xr (q + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      let k := (n - 3) / 4
      have hmod : (n - 3) % 4 = 0 ∨ (n - 3) % 4 = 1 ∨ (n - 3) % 4 = 2 ∨ (n - 3) % 4 = 3 := by omega
      rcases hmod with hr0 | hr1 | hr2 | hr3
      · have hnv : n = 4 * k + 3 := by omega
        have hpv : p = 2 * k + 1 := by omega
        have hqv : q = 2 * k + 1 := by omega
        rw [hpv, hqv, hnv]
        have hp1e : (2 * k + 1 + 1) % 2 = 0 := by omega
        simp only [hp1e, ↓reduceIte]
        have hsub : 4 * k + 3 - 1 = 2 * (2 * k + 1) := by omega
        have ha58 : a005811 (4 * k + 3 - 1) = a037834 (2 * k + 1) + 2 := by
          rw [hsub, a005811_two_mul (by omega), ← a037834_add_one (by omega)]
          simp
        have hro : runsOfOnes (4 * k + 3 - 1) = runsOfOnes (2 * k + 1) := by
          rw [hsub, runsOfOnes_two_mul]
        have ht_q1 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, mul_two_right_div_two]
        have ht_q2 : (2 * k + 1 + 1) * (2 * k + 1) / 2 = (k + 1) * (2 * k + 1) := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, mul_two_div_two]
        have ht_n : (4 * k + 3 - 1) * (4 * k + 3) / 2 = (2 * k + 1) * (4 * k + 3) := by
          rw [show 4 * k + 3 - 1 = 2 * (2 * k + 1) by omega, mul_two_div_two]
        have hpar_q1 : ((2 * k + 1) * (k + 1)) % 2 = (k + 1) % 2 := by
          rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod]
        have hpar_q2 : ((k + 1) * (2 * k + 1)) % 2 = (k + 1) % 2 := by
          rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
        have hpar_n : ((2 * k + 1) * (4 * k + 3)) % 2 = 1 := by
          rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, show (4 * k + 3) % 2 = 1 by omega]
        have hd1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have hd2 : (2 * k + 1) / 2 = k := by omega
        rw [hd1, hd2, ht_q1, ht_q2, ht_n, hro, ha58]
        have hE1 : powNegOne (k + 1) * 2 *
            (powNegOne (2 * k + 1) * powNegOne ((2 * k + 1) * (k + 1) + runsOfOnes (2 * k + 1))) =
            powNegOne (1 + (4 * k + 3) + (2 * k + 1) * (4 * k + 3) + runsOfOnes (2 * k + 1)) * 2 := by
          rw [Int.mul_right_comm (powNegOne (k + 1)) 2, ← powNegOne_add, ← powNegOne_add]
          congr 1; apply powNegOne_mod2; omega
        have hE2 : -(powNegOne (2 * k + 1) * powNegOne k *
            (powNegOne (2 * k + 1) * powNegOne (1 + (k + 1) * (2 * k + 1) + runsOfOnes (2 * k + 1)))) =
            powNegOne (1 + (4 * k + 3) + (2 * k + 1) * (4 * k + 3) + runsOfOnes (2 * k + 1)) := by
          rw [← powNegOne_add, ← powNegOne_add, ← powNegOne_add, ← Int.neg_one_mul,
            ← powNegOne_one, ← powNegOne_add]
          apply powNegOne_mod2; omega
        rw [hE1, ← Int.mul_assoc (powNegOne (2 * k + 1)), ← Int.mul_assoc (powNegOne (2 * k + 1) * powNegOne k),
          Int.sub_eq_add_neg, ← Int.neg_mul, hE2, int_ofNat_add, Int.mul_add, Int.add_comm]
        rfl
      · have hnv : n = 4 * k + 4 := by omega
        have hpv : p = 2 * k + 2 := by omega
        have hqv : q = 2 * k + 1 := by omega
        rw [hpv, hqv, hnv]
        have hp1o : ¬ (2 * k + 2 + 1) % 2 = 0 := by omega
        simp only [hp1o, ↓reduceIte, Int.mul_one]
        have hsub : 4 * k + 4 - 1 = 2 * (2 * k + 1) + 1 := by omega
        have ha58 : a005811 (4 * k + 4 - 1) = a037834 (2 * k + 1) + 1 := by
          rw [hsub, a005811_two_mul_add_one (by omega), ← a037834_add_one (by omega)]
          simp
        have hro : runsOfOnes (4 * k + 4 - 1) = runsOfOnes (2 * k + 1) := by
          rw [hsub, runsOfOnes_two_mul_add_one]
          simp
        have ht_q1 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, mul_two_right_div_two]
        have ht_q2 : (2 * k + 1 + 1) * (2 * k + 1) / 2 = (k + 1) * (2 * k + 1) := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, mul_two_div_two]
        have ht_n : (4 * k + 4 - 1) * (4 * k + 4) / 2 = (4 * k + 3) * (2 * k + 2) := by
          rw [show 4 * k + 4 - 1 = 4 * k + 3 by omega, show 4 * k + 4 = 2 * (2 * k + 2) by omega,
            mul_two_right_div_two]
        have hpar_q1 : ((2 * k + 1) * (k + 1)) % 2 = (k + 1) % 2 := by
          rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod]
        have hpar_q2 : ((k + 1) * (2 * k + 1)) % 2 = (k + 1) % 2 := by
          rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
        have hpar_n : ((4 * k + 3) * (2 * k + 2)) % 2 = 0 := by
          rw [Nat.mul_mod, show (2 * k + 2) % 2 = 0 by omega]; simp
        have hd1 : (2 * k + 2 + 1) / 2 = k + 1 := by omega
        have hd2 : (2 * k + 2) / 2 = k + 1 := by omega
        rw [hd1, hd2, ht_q1, ht_q2, ht_n, hro, ha58]
        have hE1 : powNegOne (k + 1) *
            (powNegOne (2 * k + 1) * powNegOne ((2 * k + 1) * (k + 1) + runsOfOnes (2 * k + 1))) =
            powNegOne (1 + (4 * k + 4) + (4 * k + 3) * (2 * k + 2) + runsOfOnes (2 * k + 1)) := by
          rw [← powNegOne_add, ← powNegOne_add]; apply powNegOne_mod2; omega
        have hE2 : -(powNegOne (2 * k + 2) * powNegOne (k + 1) *
            (powNegOne (2 * k + 1) * powNegOne (1 + (k + 1) * (2 * k + 1) + runsOfOnes (2 * k + 1)))) =
            powNegOne (1 + (4 * k + 4) + (4 * k + 3) * (2 * k + 2) + runsOfOnes (2 * k + 1)) := by
          rw [← powNegOne_add, ← powNegOne_add, ← powNegOne_add, ← Int.neg_one_mul,
            ← powNegOne_one, ← powNegOne_add]
          apply powNegOne_mod2; omega
        rw [hE1, ← Int.mul_assoc (powNegOne (2 * k + 1)), ← Int.mul_assoc (powNegOne (2 * k + 2) * powNegOne (k + 1)),
          Int.sub_eq_add_neg, ← Int.neg_mul, hE2, int_ofNat_add, Int.mul_add, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, Int.add_comm]
      · have hnv : n = 4 * k + 5 := by omega
        have hpv : p = 2 * k + 2 := by omega
        have hqv : q = 2 * k + 2 := by omega
        rw [hpv, hqv, hnv]
        have hp1o : ¬ (2 * k + 2 + 1) % 2 = 0 := by omega
        simp only [hp1o, ↓reduceIte, Int.mul_one]
        have hsub : 4 * k + 5 - 1 = 2 * (2 * k + 2) := by omega
        have hqe : (2 * k + 2) % 2 = 0 := by omega
        have ha58 : a005811 (4 * k + 5 - 1) = a037834 (2 * k + 2) + 1 := by
          rw [hsub, a005811_two_mul (by omega), ← a037834_add_one (by omega)]
          simp [hqe]
        have hro : runsOfOnes (4 * k + 5 - 1) = runsOfOnes (2 * k + 2) := by
          rw [hsub, runsOfOnes_two_mul]
        have ht_q1 : (2 * k + 2) * (2 * k + 2 + 1) / 2 = (k + 1) * (2 * k + 3) := by
          rw [show 2 * k + 2 = 2 * (k + 1) by omega, show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
            mul_two_div_two]
        have ht_q2 : (2 * k + 2 + 1) * (2 * k + 2) / 2 = (2 * k + 3) * (k + 1) := by
          rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega, show 2 * k + 2 = 2 * (k + 1) by omega,
            mul_two_right_div_two]
        have ht_n : (4 * k + 5 - 1) * (4 * k + 5) / 2 = (2 * k + 2) * (4 * k + 5) := by
          rw [show 4 * k + 5 - 1 = 2 * (2 * k + 2) by omega, mul_two_div_two]
        have hpar_q1 : ((k + 1) * (2 * k + 3)) % 2 = (k + 1) % 2 := by
          rw [Nat.mul_mod, show (2 * k + 3) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
        have hpar_q2 : ((2 * k + 3) * (k + 1)) % 2 = (k + 1) % 2 := by
          rw [Nat.mul_mod, show (2 * k + 3) % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod]
        have hpar_n : ((2 * k + 2) * (4 * k + 5)) % 2 = 0 := by
          rw [Nat.mul_mod, show (2 * k + 2) % 2 = 0 by omega]; simp
        have hd1 : (2 * k + 2 + 1) / 2 = k + 1 := by omega
        have hd2 : (2 * k + 2) / 2 = k + 1 := by omega
        rw [hd1, hd2, ht_q1, ht_q2, ht_n, hro, ha58]
        have hE1 : powNegOne (k + 1) *
            (powNegOne (2 * k + 2) * powNegOne ((k + 1) * (2 * k + 3) + runsOfOnes (2 * k + 2))) =
            powNegOne (1 + (4 * k + 5) + (2 * k + 2) * (4 * k + 5) + runsOfOnes (2 * k + 2)) := by
          rw [← powNegOne_add, ← powNegOne_add]; apply powNegOne_mod2; omega
        have hE2 : -(powNegOne (2 * k + 2) * powNegOne (k + 1) *
            (powNegOne (2 * k + 2) * powNegOne (1 + (2 * k + 3) * (k + 1) + runsOfOnes (2 * k + 2)))) =
            powNegOne (1 + (4 * k + 5) + (2 * k + 2) * (4 * k + 5) + runsOfOnes (2 * k + 2)) := by
          rw [← powNegOne_add, ← powNegOne_add, ← powNegOne_add, ← Int.neg_one_mul,
            ← powNegOne_one, ← powNegOne_add]
          apply powNegOne_mod2; omega
        rw [hE1, ← Int.mul_assoc (powNegOne (2 * k + 2)), ← Int.mul_assoc (powNegOne (2 * k + 2) * powNegOne (k + 1)),
          Int.sub_eq_add_neg, ← Int.neg_mul, hE2, int_ofNat_add, Int.mul_add, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, Int.add_comm]
      · have hnv : n = 4 * k + 6 := by omega
        have hpv : p = 2 * k + 3 := by omega
        have hqv : q = 2 * k + 2 := by omega
        rw [hpv, hqv, hnv]
        have hp1e : (2 * k + 3 + 1) % 2 = 0 := by omega
        simp only [hp1e, ↓reduceIte]
        have hsub : 4 * k + 6 - 1 = 2 * (2 * k + 2) + 1 := by omega
        have hqe : (2 * k + 2) % 2 = 0 := by omega
        have ha58 : a005811 (4 * k + 6 - 1) = a037834 (2 * k + 2) + 2 := by
          rw [hsub, a005811_two_mul_add_one (by omega), ← a037834_add_one (by omega)]
          simp [hqe]
        have hro : runsOfOnes (4 * k + 6 - 1) = runsOfOnes (2 * k + 2) + 1 := by
          rw [hsub, runsOfOnes_two_mul_add_one]
          simp [hqe]
        have ht_q1 : (2 * k + 2) * (2 * k + 2 + 1) / 2 = (k + 1) * (2 * k + 3) := by
          rw [show 2 * k + 2 = 2 * (k + 1) by omega, show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
            mul_two_div_two]
        have ht_q2 : (2 * k + 2 + 1) * (2 * k + 2) / 2 = (2 * k + 3) * (k + 1) := by
          rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega, show 2 * k + 2 = 2 * (k + 1) by omega,
            mul_two_right_div_two]
        have ht_n : (4 * k + 6 - 1) * (4 * k + 6) / 2 = (4 * k + 5) * (2 * k + 3) := by
          rw [show 4 * k + 6 - 1 = 4 * k + 5 by omega, show 4 * k + 6 = 2 * (2 * k + 3) by omega,
            mul_two_right_div_two]
        have hpar_q1 : ((k + 1) * (2 * k + 3)) % 2 = (k + 1) % 2 := by
          rw [Nat.mul_mod, show (2 * k + 3) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
        have hpar_q2 : ((2 * k + 3) * (k + 1)) % 2 = (k + 1) % 2 := by
          rw [Nat.mul_mod, show (2 * k + 3) % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod]
        have hpar_n : ((4 * k + 5) * (2 * k + 3)) % 2 = 1 := by
          rw [Nat.mul_mod, show (4 * k + 5) % 2 = 1 by omega, show (2 * k + 3) % 2 = 1 by omega]
        have hd1 : (2 * k + 3 + 1) / 2 = k + 2 := by omega
        have hd2 : (2 * k + 3) / 2 = k + 1 := by omega
        rw [hd1, hd2, ht_q1, ht_q2, ht_n, hro, ha58]
        have hE1 : powNegOne (k + 2) * 2 *
            (powNegOne (2 * k + 2) * powNegOne ((k + 1) * (2 * k + 3) + runsOfOnes (2 * k + 2))) =
            powNegOne (1 + (4 * k + 6) + (4 * k + 5) * (2 * k + 3) + (runsOfOnes (2 * k + 2) + 1)) * 2 := by
          rw [Int.mul_right_comm (powNegOne (k + 2)) 2, ← powNegOne_add, ← powNegOne_add]
          congr 1; apply powNegOne_mod2; omega
        have hE2 : -(powNegOne (2 * k + 3) * powNegOne (k + 1) *
            (powNegOne (2 * k + 2) * powNegOne (1 + (2 * k + 3) * (k + 1) + runsOfOnes (2 * k + 2)))) =
            powNegOne (1 + (4 * k + 6) + (4 * k + 5) * (2 * k + 3) + (runsOfOnes (2 * k + 2) + 1)) := by
          rw [← powNegOne_add, ← powNegOne_add, ← powNegOne_add, ← Int.neg_one_mul,
            ← powNegOne_one, ← powNegOne_add]
          apply powNegOne_mod2; omega
        rw [hE1, ← Int.mul_assoc (powNegOne (2 * k + 2)), ← Int.mul_assoc (powNegOne (2 * k + 3) * powNegOne (k + 1)),
          Int.sub_eq_add_neg, ← Int.neg_mul, hE2, int_ofNat_add, Int.mul_add, Int.add_comm]
        rfl

theorem barry_conjecture_15_16_signed (sgn : Int) (hsgn : sgn * sgn = 1) (n : Nat) (hn : 1 ≤ n) :
    hankelDet (barrySeq15 (seriesInv (evenExpand gRueppel)) sgn) 0 (n + 1) =
      powNegOne (1 + n + (n - 1) * n / 2 + runsOfOnes (n - 1)) * (a005811 (n - 1) : Int) :=
  barry_conjecture_15_16_signed_general
    (seriesInv_isPowerSeriesInv (evenExpand gRueppel) (by simp [evenExpand, gRueppel_zero]))
    sgn hsgn n hn

theorem barry_conjecture_15 (n : Nat) (hn : 1 ≤ n) :
    (hankelDet (barrySeq15 (seriesInv (evenExpand gRueppel)) (-1)) 0 (n + 1)).natAbs = a005811 (n - 1) := by
  rw [barry_conjecture_15_16_signed (-1) rfl n hn, natAbs_powNegOne_mul]

theorem barry_conjecture_16 (n : Nat) (hn : 1 ≤ n) :
    (hankelDet (barrySeq15 (seriesInv (evenExpand gRueppel)) 1) 0 (n + 1)).natAbs = a005811 (n - 1) := by
  rw [barry_conjecture_15_16_signed 1 rfl n hn, natAbs_powNegOne_mul]

end BarryRueppelRunsHankel

#print axioms BarryRueppelRunsHankel.rueppel_H0_one_add_xr
#print axioms BarryRueppelRunsHankel.rueppel_H3_inv
#print axioms BarryRueppelRunsHankel.rueppel_H0_one_add_x_a8
#print axioms BarryRueppelRunsHankel.barry_conjecture_4_signed
#print axioms BarryRueppelRunsHankel.barry_conjecture_4
#print axioms BarryRueppelRunsHankel.barry_conjecture_13_signed_general
#print axioms BarryRueppelRunsHankel.barry_conjecture_13_signed
#print axioms BarryRueppelRunsHankel.barry_conjecture_13
#print axioms BarryRueppelRunsHankel.barry_conjecture_15_16_signed_general
#print axioms BarryRueppelRunsHankel.barry_conjecture_15_16_signed
#print axioms BarryRueppelRunsHankel.barry_conjecture_15
#print axioms BarryRueppelRunsHankel.barry_conjecture_16
