import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2289

def st (a c : Fin 3) : ℤ := if (a.val+1) % 3 = c.val then 1 else -1

def S (g : ℕ → Fin 3) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, st (g i) (g (i+1))

def HX (f : ℕ → ℕ → Fin 3) (x y n : ℕ) : ℤ := ∑ i ∈ Finset.range n, st (f (x+i) y) (f (x+i+1) y)

def VY (f : ℕ → ℕ → Fin 3) (x y n : ℕ) : ℤ := ∑ i ∈ Finset.range n, st (f x (y+i)) (f x (y+i+1))

def R (f : ℕ → ℕ → Fin 3) (x y m n : ℕ) : ℤ := HX f x y m + VY f (x+m) y n - HX f x (y+n) m - VY f x y n

def Leg (D : ℕ) (T : ℕ → ℕ → Prop) (f : ℕ → ℕ → Fin 3) : Prop := ∀ x ≤ D, ∀ y ≤ D, T x y →
    (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → T x (y+1) → f x y ≠ f x (y+1))

def col (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩

theorem st_cases : ∀ a c : Fin 3, a ≠ c →
    (st a c = 1 ∧ c.val = (a.val+1) % 3) ∨ (st a c = -1 ∧ a.val = (c.val+1) % 3) := by
  unfold st; decide

theorem st_le (a c : Fin 3) : st a c ≤ 1 := by
  unfold st; split_ifs <;> norm_num

theorem st_ge (a c : Fin 3) : -1 ≤ st a c := by
  unfold st; split_ifs <;> norm_num

theorem S_succ (g : ℕ → Fin 3) (n : ℕ) : S g (n+1) = S g n + st (g n) (g (n+1)) := by
  simp only [S, Finset.sum_range_succ]

theorem S_le (g : ℕ → Fin 3) : ∀ n, S g n ≤ n := by
  intro n
  induction n with
  | zero => simp [S]
  | succ n ih => rw [S_succ]; have := st_le (g n) (g (n+1)); push_cast; linarith

theorem S_ge (g : ℕ → Fin 3) : ∀ n : ℕ, -(n:ℤ) ≤ S g n := by
  intro n
  induction n with
  | zero => simp [S]
  | succ n ih => rw [S_succ]; have := st_ge (g n) (g (n+1)); push_cast; linarith

theorem S_seg (g : ℕ → Fin 3) : ∀ n, (∀ i < n, g i ≠ g (i+1)) →
    (S g n - n) % 2 = 0 ∧ (S g n - (g n).val + (g 0).val) % 3 = 0 ∧ S g n ≤ n ∧ -(n:ℤ) ≤ S g n := by
  intro n
  induction n with
  | zero => intro _; simp [S]
  | succ n ih =>
    intro hg
    obtain ⟨i1, i2, i3, i4⟩ := ih (fun i hi => hg i (by omega))
    have key := st_cases (g n) (g (n+1)) (hg n (by omega))
    have := (g n).isLt
    have := (g (n+1)).isLt
    have := (g 0).isLt
    rw [S_succ]
    push_cast
    omega

theorem st_col_up (a c : ℕ) (h : c % 3 = (a + 1) % 3) : st (col a) (col c) = 1 := by
  unfold st col
  simp only
  split_ifs with hh
  · rfl
  · omega

theorem st_col_dn (a c : ℕ) (h : c % 3 = (a + 2) % 3) : st (col a) (col c) = -1 := by
  unfold st col
  simp only
  split_ifs with hh
  · omega
  · rfl

theorem col_ne (a c : ℕ) (h : c % 3 = (a + 1) % 3 ∨ c % 3 = (a + 2) % 3) : col a ≠ col c := by
  intro e
  have := congrArg Fin.val e
  simp only [col] at this
  omega

theorem HX_S (f : ℕ → ℕ → Fin 3) (x y n : ℕ) : HX f x y n = S (fun i => f (x+i) y) n := rfl

theorem VY_S (f : ℕ → ℕ → Fin 3) (x y n : ℕ) : VY f x y n = S (fun i => f x (y+i)) n := rfl

theorem HX_add (f : ℕ → ℕ → Fin 3) (x y m k : ℕ) : HX f x y (m+k) = HX f x y m + HX f (x+m) y k := by
  simp only [HX, Finset.sum_range_add, Nat.add_assoc]

theorem VY_add (f : ℕ → ℕ → Fin 3) (x y m k : ℕ) : VY f x y (m+k) = VY f x y m + VY f x (y+m) k := by
  simp only [VY, Finset.sum_range_add, Nat.add_assoc]

theorem R_addx (f : ℕ → ℕ → Fin 3) (x y m k n : ℕ) :
    R f x y (m+k) n = R f x y m n + R f (x+m) y k n := by
  unfold R
  rw [HX_add, HX_add, show x + (m+k) = x + m + k by omega]
  ring

theorem R_addy (f : ℕ → ℕ → Fin 3) (x y m n k : ℕ) :
    R f x y m (n+k) = R f x y m n + R f x (y+n) m k := by
  unfold R
  rw [VY_add, VY_add, show y + (n+k) = y + n + k by omega]
  ring

theorem rect_bd (D : ℕ) (T : ℕ → ℕ → Prop) (f : ℕ → ℕ → Fin 3) (hL : Leg D T f) (x y m n : ℕ)
    (hx : x + m ≤ D) (hy : y + n ≤ D)
    (hb1 : ∀ i ≤ m, T (x+i) y ∧ T (x+i) (y+n)) (hb2 : ∀ j ≤ n, T x (y+j) ∧ T (x+m) (y+j)) :
    R f x y m n % 6 = 0 ∧ R f x y m n ≤ 2*((m:ℤ)+n) ∧ -(2*((m:ℤ)+n)) ≤ R f x y m n := by
  have s1 := S_seg (fun i => f (x+i) y) m (fun i hi =>
    (hL (x+i) (by omega) y (by omega) (hb1 i (by omega)).1).1 (by omega) (hb1 (i+1) (by omega)).1)
  have s2 := S_seg (fun j => f (x+m) (y+j)) n (fun j hj =>
    (hL (x+m) (by omega) (y+j) (by omega) (hb2 j (by omega)).2).2 (by omega) (hb2 (j+1) (by omega)).2)
  have s3 := S_seg (fun i => f (x+i) (y+n)) m (fun i hi =>
    (hL (x+i) (by omega) (y+n) (by omega) (hb1 i (by omega)).2).1 (by omega) (hb1 (i+1) (by omega)).2)
  have s4 := S_seg (fun j => f x (y+j)) n (fun j hj =>
    (hL x (by omega) (y+j) (by omega) (hb2 j (by omega)).1).2 (by omega) (hb2 (j+1) (by omega)).1)
  simp only [Nat.add_zero] at s1 s2 s3 s4
  unfold R
  rw [HX_S, HX_S, VY_S, VY_S]
  omega

theorem rect_zero (D : ℕ) (T : ℕ → ℕ → Prop) (f : ℕ → ℕ → Fin 3) (hL : Leg D T f) (x y n : ℕ)
    (hy : y + n ≤ D) : ∀ m, x + m ≤ D → (∀ i ≤ m, ∀ j ≤ n, T (x+i) (y+j)) → R f x y m n = 0 := by
  intro m
  induction m with
  | zero => intro _ _; simp [R, HX]
  | succ m ih =>
    intro hx hT
    rw [R_addx, ih (by omega) (fun i hi j hj => hT i (by omega) j hj)]
    have col1 : ∀ k, k ≤ n → R f (x+m) y 1 k = 0 := by
      intro k
      induction k with
      | zero => intro _; simp [R, VY]
      | succ k ihk =>
        intro hk
        rw [R_addy, ihk (by omega)]
        have := rect_bd D T f hL (x+m) (y+k) 1 1 (by omega) (by omega)
          (fun i hi => ⟨by
            have := hT (m+i) (by omega) k (by omega); rwa [Nat.add_assoc],
           by have := hT (m+i) (by omega) (k+1) (by omega); rwa [Nat.add_assoc, Nat.add_assoc]⟩)
          (fun j hj => ⟨by
            have := hT m (by omega) (k+j) (by omega); rwa [Nat.add_assoc],
           by have := hT (m+1) (by omega) (k+j) (by omega); rwa [Nat.add_assoc, Nat.add_assoc]⟩)
        push_cast at this
        omega
    rw [col1 n le_rfl]
    ring

theorem S_up (g : ℕ → Fin 3) (c : ℕ) : ∀ n, (∀ i ≤ n, (g i).val = (c + i) % 3) → S g n = n := by
  intro n
  induction n with
  | zero => intro _; simp [S]
  | succ n ih =>
    intro h
    rw [S_succ, ih (fun i hi => h i (by omega))]
    have e1 := h n (by omega)
    have e2 := h (n+1) le_rfl
    have : st (g n) (g (n+1)) = 1 := by
      unfold st
      rw [if_pos (by omega)]
    rw [this]; push_cast; ring

theorem sum_flip (t : ℕ) : ∀ n, (∑ i ∈ Finset.range n, (if i < t then (-1:ℤ) else 1)) = (n:ℤ) - 2 * (min n t : ℕ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · rw [min_eq_left (by omega), min_eq_left (by omega)]; push_cast; ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]; push_cast; ring

theorem S_flip (g : ℕ → Fin 3) (n t : ℕ) (ht : t ≤ n)
    (h1 : ∀ i < n, i < t → st (g i) (g (i+1)) = -1)
    (h2 : ∀ i < n, t ≤ i → st (g i) (g (i+1)) = 1) : S g n = (n:ℤ) - 2 * t := by
  have : S g n = ∑ i ∈ Finset.range n, (if i < t then (-1:ℤ) else 1) := by
    unfold S
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    split_ifs with h
    · exact h1 i hi h
    · exact h2 i hi (by omega)
  rw [this, sum_flip, min_eq_right ht]

theorem succ_divmod (p x : ℕ) (hp : 0 < p) :
    ((x+1) % p = x % p + 1 ∧ (x+1) / p = x / p ∧ x % p + 1 < p) ∨
    ((x+1) % p = 0 ∧ (x+1) / p = x / p + 1 ∧ x % p + 1 = p) := by
  have h1 := Nat.div_add_mod x p
  have h2 := Nat.mod_lt x hp
  by_cases h : x % p + 1 < p
  · left
    have e : x + 1 = p * (x / p) + (x % p + 1) := by omega
    refine ⟨?_, ?_, h⟩
    · rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
    · rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt h, Nat.add_zero]
  · right
    have e : x + 1 = p * (x / p + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    refine ⟨?_, ?_, by omega⟩
    · rw [e, Nat.mul_mod_right]
    · rw [e, Nat.mul_div_cancel_left _ hp]

theorem mod_cases (p y : ℕ) :
    (y < p ∧ y % p = y) ∨ (p ≤ y ∧ y < 2*p ∧ y % p = y - p) ∨ 2*p ≤ y := by
  by_cases h1 : y < p
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · by_cases h2 : y < 2*p
    · refine Or.inr (Or.inl ⟨by omega, h2, ?_⟩)
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    · exact Or.inr (Or.inr (by omega))

theorem divmod_lin (p a r : ℕ) (hr : r < p) : (a*p + r) % p = r ∧ (a*p + r) / p = a := by
  have hp : 0 < p := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, Nat.add_zero]

theorem cutbound (k m b p l D : ℕ) (hk : 0 < k) (hm : 0 < m) (hl : l = 3*k) (hp : p = b + l)
    (hD : D = (m+1)*p + b) (f : ℕ → ℕ → Fin 3)
    (hL : Leg D (fun x y => x % p ≤ b ∨ y % p ≤ b) f)
    (hrim : ∀ x ≤ D, ∀ y ≤ D, x = 0 ∨ x = D ∨ y = 0 ∨ y = D → (f x y).val = (x+y) % 3)
    (w0 : ℕ → ℤ) (h0 : ∀ a ≤ m, R f (a*p+b) b l l = 6 * w0 a)
    (w1 : ℤ) (h1 : R f b (p+b) l l = 6 * w1) :
    -(2*(l:ℤ)) ≤ 6 * (∑ a ∈ Finset.range (m+1), w0 a + w1) := by
  have hbp : b < p := by omega
  have hDp : D = p + (m*p + b) := by rw [hD, Nat.succ_mul]; omega
  have hmp : ∀ a, a ≤ m → a*p + p ≤ (m+1)*p := by
    intro a ha
    have := Nat.mul_le_mul_right p (show a + 1 ≤ m + 1 by omega)
    rwa [Nat.succ_mul] at this
  have h2p : 2*p ≤ (m+1)*p := Nat.mul_le_mul_right p (show 2 ≤ m + 1 by omega)
  have modb : ∀ i ≤ b, ∀ a, (a*p + i) % p ≤ b := fun i hi a => by
    rw [(divmod_lin p a i (by omega)).1]; exact hi

  have hcol : ∀ j, j ≤ m+1 → R f 0 b (j*p) l = 6 * ∑ a ∈ Finset.range j, w0 a := by
    intro j
    induction j with
    | zero => intro _; simp [R, HX]
    | succ j ih =>
      intro hj
      have hjp := hmp j (by omega)
      rw [show (j+1)*p = j*p + b + l by rw [Nat.succ_mul, hp]; ring, R_addx, R_addx]
      simp only [zero_add]
      have z := rect_zero D _ f hL (j*p) b l (by omega) b (by omega)
        (fun i hi jj hjj => Or.inl (modb i hi j))
      rw [z, ih (by omega), h0 j (by omega), Finset.sum_range_succ]
      ring
  have hlast : R f ((m+1)*p) b b l = 0 :=
    rect_zero D _ f hL ((m+1)*p) b l (by omega) b (by omega)
      (fun i hi jj hjj => Or.inl (modb i hi (m+1)))
  have hstrip : R f 0 b D l = 6 * ∑ a ∈ Finset.range (m+1), w0 a := by
    rw [hD, R_addx, hcol (m+1) le_rfl]
    simp only [zero_add]
    rw [hlast]; ring
  have hbar0 : R f 0 0 D b = 0 :=
    rect_zero D _ f hL 0 0 b (by omega) D (by omega)
      (fun i hi j hj => Or.inr (by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; exact hj))
  have hbar1 : R f 0 p D b = 0 :=
    rect_zero D _ f hL 0 p b (by omega) D (by omega)
      (fun i hi j hj => Or.inr (by
        have := (divmod_lin p 1 j (by omega)).1
        rw [Nat.one_mul] at this; rw [this]; exact hj))
  have hQ1 : R f 0 0 D (p+b) = 6 * ∑ a ∈ Finset.range (m+1), w0 a := by
    rw [show p + b = b + l + b by omega, R_addy, R_addy]
    simp only [zero_add]
    rw [hbar0, hstrip, show b + l = p by omega, hbar1]; ring
  have hv0 : R f 0 (p+b) b l = 0 :=
    rect_zero D _ f hL 0 (p+b) l (by omega) b (by omega)
      (fun i hi j hj => Or.inl (by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; exact hi))
  have hQ2 : R f 0 (p+b) p l = 6 * w1 := by
    rw [show p = b + l by omega, R_addx]
    simp only [zero_add]
    rw [show b + l = p by omega, hv0, h1]; ring

  have r1 : HX f 0 0 D = D := by
    rw [HX_S]
    apply S_up _ 0
    intro i hi
    have := hrim (0+i) (by omega) 0 (by omega) (Or.inr (Or.inr (Or.inl rfl)))
    simpa using this
  have r2 : VY f D 0 (p+b) = ((p+b : ℕ) : ℤ) := by
    rw [VY_S]
    apply S_up _ D
    intro i hi
    have := hrim D le_rfl (0+i) (by omega) (Or.inr (Or.inl rfl))
    simpa using this
  have r3 : VY f 0 0 (p+b) = ((p+b : ℕ) : ℤ) := by
    rw [VY_S]
    apply S_up _ 0
    intro i hi
    have := hrim 0 (by omega) (0+i) (by omega) (Or.inl rfl)
    simpa using this
  have r4 : VY f 0 (p+b) l = l := by
    rw [VY_S]
    apply S_up _ (p+b)
    intro i hi
    have := hrim 0 (by omega) (p+b+i) (by omega) (Or.inl rfl)
    simpa using this
  have b1 : HX f p (p+b) (m*p+b) ≤ ((m*p+b : ℕ) : ℤ) := by rw [HX_S]; exact S_le _ _
  have b2 : -(l:ℤ) ≤ VY f p (p+b) l := by rw [VY_S]; exact S_ge _ _
  have b3 : HX f 0 (p+b+l) p ≤ (p:ℤ) := by rw [HX_S]; exact S_le _ _
  have e1 : HX f 0 (p+b) D = HX f 0 (p+b) p + HX f p (p+b) (m*p+b) := by
    rw [hDp, HX_add]; simp only [zero_add]
  unfold R at hQ1 hQ2
  simp only [zero_add] at hQ1 hQ2
  rw [r1, r2, r3, e1] at hQ1
  rw [r4] at hQ2
  have hDc : (D:ℤ) = (p:ℤ) + ((m*p+b : ℕ) : ℤ) := by rw [hDp]; push_cast; ring
  linarith

def psi (p b : ℕ) (N0 N1 M : ℕ → ℕ) (r q y : ℕ) : ℕ :=
  if r ≤ b then min (3 * N0 q) (y - b) + min (3 * N1 q) (y - (p + b))
  else if p ≤ y ∧ y ≤ p + b then min (r - b) (3 * M q) else 0

def Hh (p b : ℕ) (N0 N1 M : ℕ → ℕ) (x y : ℕ) : ℕ := x + y + psi p b N0 N1 M (x % p) (x / p) y

theorem H_hstep (k b p l : ℕ) (hk : 0 < k) (hl : l = 3*k) (hp : p = b + l) (N0 N1 M : ℕ → ℕ)
    (h0 : ∀ q, N0 q ≤ k) (h1 : ∀ q, N1 q ≤ k) (hM : ∀ q, M q ≤ k) (x y : ℕ)
    (m1 : x % p ≤ b ∨ y % p ≤ b) (m2 : (x+1) % p ≤ b ∨ y % p ≤ b) :
    Hh p b N0 N1 M (x+1) y % 3 = (Hh p b N0 N1 M x y + 1) % 3 ∨
    Hh p b N0 N1 M (x+1) y % 3 = (Hh p b N0 N1 M x y + 2) % 3 := by
  have hs := succ_divmod p x (by omega)
  have hy := mod_cases p y
  have a1 := h0 (x/p); have a2 := h0 (x/p+1); have a3 := h1 (x/p); have a4 := h1 (x/p+1)
  have a5 := hM (x/p); have a6 := hM (x/p+1)
  unfold Hh psi
  rcases hs with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · rw [e1, e2]; rw [e1] at m2
    generalize x % p = r at *
    generalize y % p = ry at *
    generalize x / p = q at *
    generalize N0 q = n0 at *
    generalize N1 q = n1 at *
    generalize M q = mm at *
    split_ifs <;> omega
  · rw [e1, e2]; rw [e1] at m2
    generalize x % p = r at *
    generalize y % p = ry at *
    generalize x / p = q at *
    generalize N0 q = n0 at *
    generalize N1 q = n1 at *
    generalize M q = mm at *
    generalize N0 (q+1) = n0' at *
    generalize N1 (q+1) = n1' at *
    generalize M (q+1) = mm' at *
    split_ifs <;> omega

theorem H_vstep (k b p l : ℕ) (hk : 0 < k) (hl : l = 3*k) (hp : p = b + l) (N0 N1 M : ℕ → ℕ)
    (h0 : ∀ q, N0 q ≤ k) (h1 : ∀ q, N1 q ≤ k) (x y : ℕ)
    (m1 : x % p ≤ b ∨ y % p ≤ b) (m2 : x % p ≤ b ∨ (y+1) % p ≤ b) :
    Hh p b N0 N1 M x (y+1) % 3 = (Hh p b N0 N1 M x y + 1) % 3 ∨
    Hh p b N0 N1 M x (y+1) % 3 = (Hh p b N0 N1 M x y + 2) % 3 := by
  have hy := mod_cases p y
  have hy' := mod_cases p (y+1)
  have a1 := h0 (x/p); have a3 := h1 (x/p)
  unfold Hh psi
  generalize x % p = r at *
  generalize y % p = ry at *
  generalize (y+1) % p = ry' at *
  generalize x / p = q at *
  generalize N0 q = n0 at *
  generalize N1 q = n1 at *
  generalize M q = mm at *
  split_ifs <;> omega

theorem Hh_hole (p b l : ℕ) (hp : p = b + l) (hl : 0 < l) (N0 N1 M : ℕ → ℕ) (a i y : ℕ) (hi : i ≤ l) :
    Hh p b N0 N1 M (a*p+b+i) y = a*p+b+i+y +
      (if i = 0 then min (3 * N0 a) (y - b) + min (3 * N1 a) (y - (p + b))
       else if i < l then (if p ≤ y ∧ y ≤ p + b then min i (3 * M a) else 0)
       else min (3 * N0 (a+1)) (y - b) + min (3 * N1 (a+1)) (y - (p + b))) := by
  by_cases h : i < l
  · have d := divmod_lin p a (b+i) (by omega)
    unfold Hh psi
    rw [Nat.add_assoc (a*p) b i, d.1, d.2]
    split_ifs <;> omega
  · have e : a*p+b+i = (a+1)*p + 0 := by rw [Nat.succ_mul]; omega
    have d := divmod_lin p (a+1) 0 (by omega)
    unfold Hh psi
    rw [e, d.1, d.2]
    split_ifs <;> omega

theorem H_side_h (k b p l : ℕ) (hk : 0 < k) (hl : l = 3*k) (hp : p = b + l) (N0 N1 M : ℕ → ℕ)
    (h0 : ∀ q, N0 q ≤ k) (h1 : ∀ q, N1 q ≤ k) (hM : ∀ q, M q ≤ k) (a y t : ℕ)
    (hy : (y ≤ b ∧ t = 0) ∨ (p ≤ y ∧ y ≤ p + b ∧ t = 3 * M a) ∨ (2*p ≤ y ∧ t = 0)) :
    HX (fun x y => col (Hh p b N0 N1 M x y)) (a*p+b) y l = (l:ℤ) - 2 * t := by
  have a1 := h0 a; have a2 := h0 (a+1); have a3 := h1 a; have a4 := h1 (a+1)
  have a5 := hM a
  rw [HX_S]
  apply S_flip _ l t (by omega)
  · intro i hi hit
    show st (col (Hh p b N0 N1 M (a*p+b+i) y)) (col (Hh p b N0 N1 M (a*p+b+(i+1)) y)) = -1
    apply st_col_dn
    rw [Hh_hole p b l hp (by omega) N0 N1 M a i y (by omega),
      Hh_hole p b l hp (by omega) N0 N1 M a (i+1) y (by omega)]
    generalize a*p = ap at *
    split_ifs <;> first | contradiction | omega
  · intro i hi hit
    show st (col (Hh p b N0 N1 M (a*p+b+i) y)) (col (Hh p b N0 N1 M (a*p+b+(i+1)) y)) = 1
    apply st_col_up
    rw [Hh_hole p b l hp (by omega) N0 N1 M a i y (by omega),
      Hh_hole p b l hp (by omega) N0 N1 M a (i+1) y (by omega)]
    generalize a*p = ap at *
    split_ifs <;> first | contradiction | omega

theorem H_side_v (k b p l : ℕ) (hk : 0 < k) (hl : l = 3*k) (hp : p = b + l) (N0 N1 M : ℕ → ℕ)
    (h0 : ∀ q, N0 q ≤ k) (h1 : ∀ q, N1 q ≤ k) (x y0 t : ℕ) (hx : x % p ≤ b)
    (hy : (y0 = b ∧ t = 3 * N0 (x/p)) ∨ (y0 = p + b ∧ t = 3 * N1 (x/p)) ∨ (2*p ≤ y0 ∧ t = 0)) :
    VY (fun x y => col (Hh p b N0 N1 M x y)) x y0 l = (l:ℤ) - 2 * t := by
  have a1 := h0 (x/p); have a3 := h1 (x/p)
  rw [VY_S]
  apply S_flip _ l t (by omega)
  · intro i hi hit
    show st (col (Hh p b N0 N1 M x (y0+i))) (col (Hh p b N0 N1 M x (y0+(i+1)))) = -1
    apply st_col_dn
    unfold Hh psi
    rw [if_pos hx, if_pos hx]
    generalize x / p = q at *
    generalize N0 q = n0 at *
    generalize N1 q = n1 at *
    omega
  · intro i hi hit
    show st (col (Hh p b N0 N1 M x (y0+i))) (col (Hh p b N0 N1 M x (y0+(i+1)))) = 1
    apply st_col_up
    unfold Hh psi
    rw [if_pos hx, if_pos hx]
    generalize x / p = q at *
    generalize N0 q = n0 at *
    generalize N1 q = n1 at *
    omega

theorem build (k m b p l D : ℕ) (hk : 0 < k) (hm : 0 < m) (hl : l = 3*k) (hp : p = b + l)
    (hD : D = (m+1)*p + b) (N0 N1 M : ℕ → ℕ)
    (h0 : ∀ q, N0 q ≤ k) (h1 : ∀ q, N1 q ≤ k) (hM : ∀ q, M q ≤ k)
    (z0 : N0 0 = 0) (z1 : N1 0 = 0) (e0 : N0 (m+1) = 0) (e1 : N1 (m+1) = 0) :
    ∃ f : ℕ → ℕ → Fin 3, Leg D (fun x y => x % p ≤ b ∨ y % p ≤ b) f ∧
      (∀ x ≤ D, ∀ y ≤ D, x = 0 ∨ x = D ∨ y = 0 ∨ y = D → (f x y).val = (x+y) % 3) ∧
      ∀ a1 a2 : ℕ, R f (a1*p+b) (a2*p+b) l l =
        6 * (if a2 = 0 then (N0 a1 : ℤ) + M a1 - N0 (a1+1)
             else if a2 = 1 then (N1 a1 : ℤ) - M a1 - N1 (a1+1) else 0) := by
  have h2p : 2*p ≤ (m+1)*p := Nat.mul_le_mul_right p (show 2 ≤ m + 1 by omega)
  refine ⟨fun x y => col (Hh p b N0 N1 M x y), ?_, ?_, ?_⟩
  · intro x _ y _ hxy
    refine ⟨fun _ hm2 => ?_, fun _ hm2 => ?_⟩
    · exact col_ne _ _ (H_hstep k b p l hk hl hp N0 N1 M h0 h1 hM x y hxy hm2)
    · exact col_ne _ _ (H_vstep k b p l hk hl hp N0 N1 M h0 h1 x y hxy hm2)
  · intro x hx y hy hxy
    show Hh p b N0 N1 M x y % 3 = (x + y) % 3
    have dD := divmod_lin p (m+1) b (by omega)
    rw [← hD] at dD
    have a1 := h0 (x/p); have a3 := h1 (x/p)
    unfold Hh psi
    rcases hxy with h | h | h | h
    · subst h
      rw [Nat.zero_mod, Nat.zero_div, z0, z1, if_pos (Nat.zero_le b)]
      omega
    · subst h
      rw [dD.1, dD.2, e0, e1, if_pos le_rfl]
      omega
    · subst h
      split_ifs <;> omega
    · subst h
      generalize x / p = q at *
      generalize N0 q = n0 at *
      generalize N1 q = n1 at *
      split_ifs <;> omega
  · intro a1 a2
    have dL := divmod_lin p a1 b (by omega)
    have dR := divmod_lin p (a1+1) 0 (by omega)
    have eR : a1*p + b + l = (a1+1)*p + 0 := by rw [Nat.succ_mul]; omega
    have hxL : (a1*p+b) % p ≤ b := by rw [dL.1]
    have hxR : ((a1+1)*p+0) % p ≤ b := by rw [dR.1]; omega
    unfold R
    rw [eR]
    rcases (show a2 = 0 ∨ a2 = 1 ∨ 2 ≤ a2 by omega) with h | h | h
    · subst h
      rw [if_pos rfl, Nat.zero_mul, Nat.zero_add]
      rw [H_side_h k b p l hk hl hp N0 N1 M h0 h1 hM a1 b 0 (Or.inl ⟨le_rfl, rfl⟩),
        H_side_h k b p l hk hl hp N0 N1 M h0 h1 hM a1 (b+l) (3 * M a1)
          (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)),
        H_side_v k b p l hk hl hp N0 N1 M h0 h1 ((a1+1)*p+0) b (3 * N0 (a1+1)) hxR
          (Or.inl ⟨rfl, by rw [dR.2]⟩),
        H_side_v k b p l hk hl hp N0 N1 M h0 h1 (a1*p+b) b (3 * N0 a1) hxL
          (Or.inl ⟨rfl, by rw [dL.2]⟩)]
      push_cast; ring
    · subst h
      rw [if_neg (by omega), if_pos rfl, Nat.one_mul]
      rw [H_side_h k b p l hk hl hp N0 N1 M h0 h1 hM a1 (p+b) (3 * M a1)
          (Or.inr (Or.inl ⟨by omega, le_rfl, rfl⟩)),
        H_side_h k b p l hk hl hp N0 N1 M h0 h1 hM a1 (p+b+l) 0
          (Or.inr (Or.inr ⟨by omega, rfl⟩)),
        H_side_v k b p l hk hl hp N0 N1 M h0 h1 ((a1+1)*p+0) (p+b) (3 * N1 (a1+1)) hxR
          (Or.inr (Or.inl ⟨rfl, by rw [dR.2]⟩)),
        H_side_v k b p l hk hl hp N0 N1 M h0 h1 (a1*p+b) (p+b) (3 * N1 a1) hxL
          (Or.inr (Or.inl ⟨rfl, by rw [dL.2]⟩))]
      push_cast; ring
    · have hge : 2*p ≤ a2*p := Nat.mul_le_mul_right p h
      rw [if_neg (by omega), if_neg (by omega)]
      rw [H_side_h k b p l hk hl hp N0 N1 M h0 h1 hM a1 (a2*p+b) 0
          (Or.inr (Or.inr ⟨by omega, rfl⟩)),
        H_side_h k b p l hk hl hp N0 N1 M h0 h1 hM a1 (a2*p+b+l) 0
          (Or.inr (Or.inr ⟨by omega, rfl⟩)),
        H_side_v k b p l hk hl hp N0 N1 M h0 h1 ((a1+1)*p+0) (a2*p+b) 0 hxR
          (Or.inr (Or.inr ⟨by omega, rfl⟩)),
        H_side_v k b p l hk hl hp N0 N1 M h0 h1 (a1*p+b) (a2*p+b) 0 hxL
          (Or.inr (Or.inr ⟨by omega, rfl⟩))]
      push_cast; ring

theorem st_eq : (fun (a c : Fin 3) =>
    @ite ℤ ((a.val+1) % 3 = c.val) (Classical.propDecidable _) (1 : ℤ) (-1)) = st := by
  funext a c
  unfold st
  split_ifs <;> rfl

noncomputable def profN (m : ℕ) (A : Finset (Fin m)) (a1 a2 : ℕ) : ℤ :=
  @ite ℤ (a1 = 0 ∧ a2 = 1) (Classical.propDecidable _) (-(m : ℤ))
    (@ite ℤ (∃ i : Fin m, a1 = i.val+1 ∧
        a2 = (@ite ℕ (i ∈ A) (Classical.propDecidable _) 1 0))
      (Classical.propDecidable _) (1 : ℤ) 0)

theorem profN_zero (m : ℕ) (A : Finset (Fin m)) (a2 : ℕ) :
    profN m A 0 a2 = if a2 = 1 then -(m : ℤ) else 0 := by
  unfold profN
  by_cases h : a2 = 1
  · rw [if_pos ⟨rfl, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2), if_neg h, if_neg]
    rintro ⟨i, hi, _⟩
    omega

theorem profN_succ_in (m : ℕ) (A : Finset (Fin m)) (j : Fin m) (a2 : ℕ) (hj : j ∈ A) :
    profN m A (j.val+1) a2 = if a2 = 1 then 1 else 0 := by
  unfold profN
  rw [if_neg (by omega)]
  by_cases h : a2 = 1
  · rw [if_pos h, if_pos ⟨j, rfl, by rw [if_pos hj]; exact h⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨i, hi, h2⟩
    have : i = j := Fin.ext (by omega)
    subst this
    rw [if_pos hj] at h2
    exact h h2

theorem profN_succ_out (m : ℕ) (A : Finset (Fin m)) (j : Fin m) (a2 : ℕ) (hj : j ∉ A) :
    profN m A (j.val+1) a2 = if a2 = 0 then 1 else 0 := by
  unfold profN
  rw [if_neg (by omega)]
  by_cases h : a2 = 0
  · rw [if_pos h, if_pos ⟨j, rfl, by rw [if_neg hj]; exact h⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨i, hi, h2⟩
    have : i = j := Fin.ext (by omega)
    subst this
    rw [if_neg hj] at h2
    exact h h2

theorem profN_one (m : ℕ) (A : Finset (Fin m)) (j : Fin m) :
    profN m A (j.val+1) 1 = 1 ↔ j ∈ A := by
  by_cases hj : j ∈ A
  · rw [profN_succ_in m A j 1 hj, if_pos rfl]; exact ⟨fun _ => hj, fun _ => rfl⟩
  · rw [profN_succ_out m A j 1 hj, if_neg (by omega)]
    exact ⟨fun h => absurd h (by norm_num), fun h => absurd h hj⟩

theorem profN_erase (m : ℕ) (A : Finset (Fin m)) (j : Fin m) (a1 a2 : ℕ) (ha : a1 ≤ m)
    (hne : a1 ≠ j.val+1) : profN m A a1 a2 = profN m (A.erase j) a1 a2 := by
  rcases Nat.eq_zero_or_pos a1 with h | h
  · subst h; rw [profN_zero, profN_zero]
  · obtain ⟨c, rfl⟩ : ∃ c, a1 = c+1 := ⟨a1-1, by omega⟩
    have hc : c < m := by omega
    by_cases hi : (⟨c, hc⟩ : Fin m) ∈ A
    · have hi' : (⟨c, hc⟩ : Fin m) ∈ A.erase j :=
        Finset.mem_erase.2 ⟨fun e => hne (by rw [← e]), hi⟩
      exact (profN_succ_in m A ⟨c, hc⟩ a2 hi).trans (profN_succ_in m _ ⟨c, hc⟩ a2 hi').symm
    · have hi' : (⟨c, hc⟩ : Fin m) ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
      exact (profN_succ_out m A ⟨c, hc⟩ a2 hi).trans (profN_succ_out m _ ⟨c, hc⟩ a2 hi').symm

theorem sum_prof (m : ℕ) (A : Finset (Fin m)) :
    ∑ a ∈ Finset.range (m+1), profN m A a 0 = (m : ℤ) - A.card := by
  rw [Finset.sum_range_succ', profN_zero, if_neg (by omega), add_zero,
    ← Fin.sum_univ_eq_sum_range (fun i => profN m A (i+1) 0) m]
  have : ∀ j : Fin m, profN m A (j.val+1) 0 = 1 - (if j ∈ A then (1:ℤ) else 0) := by
    intro j
    by_cases hj : j ∈ A
    · rw [profN_succ_in m A j 0 hj, if_neg (by omega), if_pos hj]; ring
    · rw [profN_succ_out m A j 0 hj, if_pos rfl, if_neg hj]; ring
  rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_sub_distrib]
  simp

def cnt {m : ℕ} (S : Finset (Fin m)) (q : ℕ) : ℕ := (S.filter (fun i => q ≤ i.val + 1)).card

theorem cnt_le {m : ℕ} (S : Finset (Fin m)) (q : ℕ) : cnt S q ≤ S.card :=
  Finset.card_filter_le _ _

theorem cnt_one {m : ℕ} (S : Finset (Fin m)) : cnt S 1 = S.card := by
  unfold cnt
  rw [Finset.filter_true_of_mem (fun i _ => by omega)]

theorem cnt_top {m : ℕ} (S : Finset (Fin m)) : cnt S (m+1) = 0 := by
  unfold cnt
  rw [Finset.filter_false_of_mem (fun i _ => by have := i.isLt; omega), Finset.card_empty]

theorem cnt_succ_in {m : ℕ} (S : Finset (Fin m)) (j : Fin m) (hj : j ∈ S) :
    cnt S (j.val+1) = cnt S (j.val+1+1) + 1 := by
  unfold cnt
  have e : S.filter (fun i => j.val+1 ≤ i.val + 1) =
      insert j (S.filter (fun i => j.val+1+1 ≤ i.val + 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hi, hle⟩
      by_cases e : i = j
      · exact Or.inl e
      · have : i.val ≠ j.val := fun h => e (Fin.ext h)
        exact Or.inr ⟨hi, by omega⟩
    · rintro (rfl | ⟨hi, hle⟩)
      · exact ⟨hj, le_rfl⟩
      · exact ⟨hi, by omega⟩
  rw [e, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, not_and]
  intro _; omega

theorem cnt_succ_out {m : ℕ} (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) :
    cnt S (j.val+1) = cnt S (j.val+1+1) := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro i hi
  have : i.val ≠ j.val := fun h => hj (by rw [← Fin.ext h]; exact hi)
  omega

def aN {m : ℕ} (S : Finset (Fin m)) (q : ℕ) : ℕ := if q = 0 then 0 else cnt S q

noncomputable def aM {m : ℕ} (A B : Finset (Fin m)) (q : ℕ) : ℕ :=
  if q = 0 then Bᶜ.card
  else @ite ℕ (∃ i : Fin m, q = i.val+1 ∧ i ∈ B ∧ i ∉ A) (Classical.propDecidable _) 1 0

theorem aN_succ {m : ℕ} (S : Finset (Fin m)) (q : ℕ) : aN S (q+1) = cnt S (q+1) := by
  unfold aN; rw [if_neg (by omega)]

theorem aM_in {m : ℕ} (A B : Finset (Fin m)) (j : Fin m) (h : j ∈ B ∧ j ∉ A) :
    aM A B (j.val+1) = 1 := by
  unfold aM; rw [if_neg (by omega), if_pos ⟨j, rfl, h⟩]

theorem aM_out {m : ℕ} (A B : Finset (Fin m)) (j : Fin m) (h : ¬ (j ∈ B ∧ j ∉ A)) :
    aM A B (j.val+1) = 0 := by
  unfold aM; rw [if_neg (by omega), if_neg]
  rintro ⟨i, hi, h2⟩
  have : i = j := Fin.ext (by omega)
  subst this
  exact h h2

theorem alloc (k m : ℕ) (hk : 0 < k) (hkm : k < m) (hm2 : m ≤ 2*k) (A : Finset (Fin m))
    (hA : A.card ≤ k) :
    ∃ N0 N1 M : ℕ → ℕ, (∀ q, N0 q ≤ k) ∧ (∀ q, N1 q ≤ k) ∧ (∀ q, M q ≤ k) ∧
      N0 0 = 0 ∧ N1 0 = 0 ∧ N0 (m+1) = 0 ∧ N1 (m+1) = 0 ∧
      ∀ a1 a2 : ℕ, a1 ≤ m →
        (if a2 = 0 then (N0 a1 : ℤ) + M a1 - N0 (a1+1)
         else if a2 = 1 then (N1 a1 : ℤ) - M a1 - N1 (a1+1) else 0) = profN m A a1 a2 := by
  obtain ⟨B, hAB, hB⟩ := Finset.exists_superset_card_eq hA (by rw [Fintype.card_fin]; omega)
  have hBc : Bᶜ.card + B.card = m := by
    have := Finset.card_compl_add_card B
    rwa [Fintype.card_fin] at this
  refine ⟨aN Bᶜ, aN B, aM A B, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro q
    unfold aN
    split_ifs
    · omega
    · have := cnt_le Bᶜ q; omega
  · intro q
    unfold aN
    split_ifs
    · omega
    · have := cnt_le B q; omega
  · intro q
    unfold aM
    split_ifs <;> omega
  · rw [aN_succ, cnt_top]
  · rw [aN_succ, cnt_top]
  · intro a1 a2 ha1
    rcases Nat.eq_zero_or_pos a1 with h | h
    · subst h
      rw [profN_zero, aN_succ, aN_succ, cnt_one, cnt_one]
      have e1 : aN Bᶜ 0 = 0 := rfl
      have e2 : aN B 0 = 0 := rfl
      have e3 : aM A B 0 = Bᶜ.card := rfl
      rw [e1, e2, e3]
      split_ifs <;> omega
    · obtain ⟨c, rfl⟩ : ∃ c, a1 = c+1 := ⟨a1-1, by omega⟩
      have hc : c < m := by omega
      have key : ∀ j : Fin m,
          (if a2 = 0 then (aN Bᶜ (j.val+1) : ℤ) + aM A B (j.val+1) - aN Bᶜ (j.val+1+1)
           else if a2 = 1 then (aN B (j.val+1) : ℤ) - aM A B (j.val+1) - aN B (j.val+1+1) else 0)
            = profN m A (j.val+1) a2 := by
        intro j
        rw [aN_succ, aN_succ, aN_succ, aN_succ]
        by_cases hjB : j ∈ B
        · have c1 := cnt_succ_in B j hjB
          have c2 := cnt_succ_out Bᶜ j (by rw [Finset.mem_compl]; exact fun h => h hjB)
          by_cases hjA : j ∈ A
          · rw [profN_succ_in m A j a2 hjA, aM_out A B j (fun h => h.2 hjA)]
            split_ifs <;> omega
          · rw [profN_succ_out m A j a2 hjA, aM_in A B j ⟨hjB, hjA⟩]
            split_ifs <;> omega
        · have hjA : j ∉ A := fun h => hjB (hAB h)
          have c1 := cnt_succ_out B j hjB
          have c2 := cnt_succ_in Bᶜ j (by rw [Finset.mem_compl]; exact hjB)
          rw [profN_succ_out m A j a2 hjA, aM_out A B j (fun h => hjB h.1)]
          split_ifs <;> omega
      exact key ⟨c, hc⟩

theorem part1 (k m b : ℕ) (hk : 0 < k) (hkm : k < m) (hm2 : m ≤ 2*k) (A : Finset (Fin m)) :
    (∃ f : ℕ → ℕ → Fin 3,
      Leg ((m+1)*(b+3*k)+b) (fun x y => x % (b+3*k) ≤ b ∨ y % (b+3*k) ≤ b) f ∧
      (∀ x ≤ (m+1)*(b+3*k)+b, ∀ y ≤ (m+1)*(b+3*k)+b,
        x = 0 ∨ x = (m+1)*(b+3*k)+b ∨ y = 0 ∨ y = (m+1)*(b+3*k)+b → (f x y).val = (x+y) % 3) ∧
      ∀ i : Fin (m+1) × Fin (m+1),
        R f (i.1.val*(b+3*k)+b) (i.2.val*(b+3*k)+b) (3*k) (3*k) = 6 * profN m A i.1.val i.2.val) ↔
    A.card ≤ k := by
  constructor
  · rintro ⟨f, hL, hrim, har⟩
    have h0 : ∀ a ≤ m, R f (a*(b+3*k)+b) b (3*k) (3*k) = 6 * profN m A a 0 := by
      intro a ha
      have := har (⟨a, by omega⟩, ⟨0, by omega⟩)
      simpa only [Nat.zero_mul, Nat.zero_add] using this
    have h1 : R f b (b+3*k+b) (3*k) (3*k) = 6 * profN m A 0 1 := by
      have := har (⟨0, by omega⟩, ⟨1, by omega⟩)
      simpa only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using this
    have cb := cutbound k m b (b+3*k) (3*k) ((m+1)*(b+3*k)+b) hk (by omega) rfl rfl rfl f hL hrim
      (fun a => profN m A a 0) h0 (profN m A 0 1) h1
    rw [sum_prof, profN_zero, if_pos rfl] at cb
    push_cast at cb
    omega
  · intro hA
    obtain ⟨N0, N1, M, h0, h1, hM, z0, z1, e0, e1, hw⟩ := alloc k m hk hkm hm2 A hA
    obtain ⟨f, hL, hrim, har⟩ := build k m b (b+3*k) (3*k) ((m+1)*(b+3*k)+b) hk (by omega) rfl rfl rfl
      N0 N1 M h0 h1 hM z0 z1 e0 e1
    refine ⟨f, hL, hrim, fun i => ?_⟩
    rw [har i.1.val i.2.val, hw i.1.val i.2.val (by have := i.1.isLt; omega)]

theorem cover (k m : ℕ) (hm : 0 < m) (fits : (Fin (m+1) × Fin (m+1) → ℤ) → Prop)
    (prof : Finset (Fin m) → Fin (m+1) × Fin (m+1) → ℤ)
    (hfit : ∀ A, fits (prof A) ↔ A.card ≤ k)
    (hp1 : ∀ (A : Finset (Fin m)) (j : Fin m),
      prof A (⟨j.val+1, by omega⟩, ⟨1, by omega⟩) = 1 ↔ j ∈ A)
    (hp2 : ∀ (A : Finset (Fin m)) (j : Fin m) (h : Fin (m+1) × Fin (m+1)),
      h.1.val ≠ j.val+1 → prof A h = prof (A.erase j) h)
    (r width : ℕ) :
    (∃ (read : Fin r → Finset (Fin (m+1) × Fin (m+1)))
        (test : Fin r → (Fin (m+1) × Fin (m+1) → ℤ) → Prop),
        (∀ i, (read i).card ≤ width) ∧
        (∀ i (u v : Fin (m+1) × Fin (m+1) → ℤ), (∀ h ∈ read i, u h = v h) → (test i u ↔ test i v)) ∧
        ∀ A : Finset (Fin m), fits (prof A) ↔ ∀ i, test i (prof A)) ↔
      ∃ block : Fin r → Finset (Fin m),
        (∀ i, (block i).card ≤ width) ∧
        ∀ P : Finset (Fin m), P.card = k+1 → ∃ i, P ⊆ block i := by
  classical
  constructor
  · rintro ⟨read, test, hc, hloc, hall⟩
    let g : Fin (m+1) × Fin (m+1) → Fin m := fun h => ⟨(h.1.val - 1) % m, Nat.mod_lt _ hm⟩
    refine ⟨fun i => (read i).image g, fun i => Finset.card_image_le.trans (hc i), ?_⟩
    intro P hP
    have hnf : ¬ fits (prof P) := by rw [hfit]; omega
    rw [hall] at hnf
    obtain ⟨i, hi⟩ := not_forall.1 hnf
    refine ⟨i, ?_⟩
    intro j hjP
    by_contra hj
    have hagree : ∀ h ∈ read i, prof P h = prof (P.erase j) h := by
      intro h hh
      apply hp2
      intro e
      apply hj
      refine Finset.mem_image.2 ⟨h, hh, ?_⟩
      apply Fin.ext
      show (h.1.val - 1) % m = j.val
      rw [e, Nat.add_sub_cancel, Nat.mod_eq_of_lt j.isLt]
    have hfe : fits (prof (P.erase j)) := by
      rw [hfit, Finset.card_erase_of_mem hjP]; omega
    exact hi ((hloc i _ _ hagree).2 ((hall _).1 hfe i))
  · rintro ⟨block, hc, hcov⟩
    let cell : Fin m → Fin (m+1) × Fin (m+1) := fun j => (⟨j.val+1, by omega⟩, ⟨1, by omega⟩)
    refine ⟨fun i => (block i).image cell,
      fun i v => ((block i).filter (fun j => v (cell j) = 1)).card ≤ k,
      fun i => Finset.card_image_le.trans (hc i), ?_, ?_⟩
    · intro i u v huv
      have : (block i).filter (fun j => u (cell j) = 1) = (block i).filter (fun j => v (cell j) = 1) := by
        apply Finset.filter_congr
        intro j hj
        rw [huv (cell j) (Finset.mem_image_of_mem cell hj)]
      show ((block i).filter (fun j => u (cell j) = 1)).card ≤ k ↔
        ((block i).filter (fun j => v (cell j) = 1)).card ≤ k
      rw [this]
    · intro A
      have ht : ∀ i, ((block i).filter (fun j => prof A (cell j) = 1)) = (block i).filter (fun j => j ∈ A) := by
        intro i
        apply Finset.filter_congr
        intro j _
        exact hp1 A j
      rw [hfit]
      constructor
      · intro hA i
        show ((block i).filter (fun j => prof A (cell j) = 1)).card ≤ k
        rw [ht]
        refine (Finset.card_le_card ?_).trans hA
        intro j hj
        exact (Finset.mem_filter.1 hj).2
      · intro h
        by_contra hA
        obtain ⟨P, hPA, hP⟩ := Finset.exists_subset_card_eq (show k+1 ≤ A.card by omega)
        obtain ⟨i, hi⟩ := hcov P hP
        have h' : ((block i).filter (fun j => prof A (cell j) = 1)).card ≤ k := h i
        rw [ht] at h'
        have : P ⊆ (block i).filter (fun j => j ∈ A) := fun j hj =>
          Finset.mem_filter.2 ⟨hi hj, hPA hj⟩
        have := Finset.card_le_card this
        omega

end PEqualNP.Outside.L_lib_2289

theorem PEqualNP.Outside.L_lib_2289 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k m b : ℕ, 0 < k → k < m → m ≤ 2*k → 0 < b →
  let s := m+1
  let l := 3*k
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (A : Finset (Fin m)) (h : F) =>
    if h.1.val = 0 ∧ h.2.val = 1 then -(m : ℤ)
    else if ∃ i : Fin m, h.1.val = i.val+1 ∧ h.2.val = (if i ∈ A then 1 else 0)
      then (1 : ℤ) else 0
  (∀ A : Finset (Fin m), fits (profile A) ↔ A.card ≤ k) ∧
    ∀ r width : ℕ,
      (∃ (read : Fin r → Finset F) (test : Fin r → V → Prop),
        (∀ i, (read i).card ≤ width) ∧
        (∀ i (u v : V), (∀ h ∈ read i, u h = v h) → (test i u ↔ test i v)) ∧
        ∀ A : Finset (Fin m), fits (profile A) ↔ ∀ i, test i (profile A)) ↔
      ∃ block : Fin r → Finset (Fin m),
        (∀ i, (block i).card ≤ width) ∧
        ∀ P : Finset (Fin m), P.card = k+1 → ∃ i, P ⊆ block i) := by
  intro k m b hk hkm hm2 hb
  intro s l p D mesh C legal rim step hx vy around F V fits profile
  have hst : ∀ a c : Fin 3, step a c = PEqualNP.Outside.L_lib_2289.st a c := fun a c =>
    congrFun (congrFun PEqualNP.Outside.L_lib_2289.st_eq a) c
  have har : ∀ (f : C) (x y : ℕ), around f x y = PEqualNP.Outside.L_lib_2289.R f x y l l := by
    intro f x y
    simp only [around, hx, vy, PEqualNP.Outside.L_lib_2289.R, PEqualNP.Outside.L_lib_2289.HX,
      PEqualNP.Outside.L_lib_2289.VY, hst]
  have h1 : ∀ A : Finset (Fin m), fits (profile A) ↔ A.card ≤ k := by
    intro A
    have key := PEqualNP.Outside.L_lib_2289.part1 k m b hk hkm hm2 A
    rw [← key]
    constructor
    · rintro ⟨f, g1, g2, g3⟩
      exact ⟨f, g1, g2, fun i => by rw [← har]; exact g3 i⟩
    · rintro ⟨f, g1, g2, g3⟩
      exact ⟨f, g1, g2, fun i => by rw [har]; exact g3 i⟩
  refine ⟨h1, ?_⟩
  exact PEqualNP.Outside.L_lib_2289.cover k m (by omega) fits profile h1
    (fun A j => PEqualNP.Outside.L_lib_2289.profN_one m A j)
    (fun A j h hne => PEqualNP.Outside.L_lib_2289.profN_erase m A j h.1.val h.2.val
      (by have := h.1.isLt; omega) hne)
