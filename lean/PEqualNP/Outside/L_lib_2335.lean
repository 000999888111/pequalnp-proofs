import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2335

def cl (n : Nat) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by omega)⟩

def ofs (s b x y : Nat) : Nat :=
  if b < x % (b+3) ∧ y % (b+3) ≤ b ∧ 1 ≤ y / (b+3) ∧ y / (b+3) < s ∧
      (x / (b+3) + y / (b+3)) % 2 = 1 then x % (b+3) - b
  else if b < y % (b+3) ∧ x % (b+3) ≤ b ∧ 1 ≤ x / (b+3) ∧ x / (b+3) < s ∧
      (x / (b+3) + y / (b+3)) % 2 = 1 then y % (b+3) - b
  else 0

def aC (s b x y : Nat) : Fin 3 := cl (x + y + ofs s b x y)

def inV (s b x y : Nat) : Prop :=
  x ≤ s*(b+3)+b ∧ y ≤ s*(b+3)+b ∧ (x % (b+3) ≤ b ∨ y % (b+3) ≤ b)

def inJ (s b x y : Nat) : Prop :=
  x % (b+3) ≤ b ∧ y % (b+3) ≤ b ∧ 1 ≤ x / (b+3) ∧ x / (b+3) < s ∧ 1 ≤ y / (b+3) ∧ y / (b+3) < s

theorem cast_eq_iff (m n : Nat) : cl m = cl n ↔ m % 3 = n % 3 := by
  rw [Fin.ext_iff]; rfl

theorem cl_val (n : Nat) : (cl n).val = n % 3 := rfl

theorem cl_add (m n : Nat) : cl (m + n) = cl m + cl n := by
  apply Fin.ext; rw [Fin.val_add, cl_val, cl_val, cl_val]; omega

theorem qr (p q r : Nat) (hr : r < p) : (q*p+r) / p = q ∧ (q*p+r) % p = r := by
  have hp : 0 < p := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem succ_qr (p x : Nat) (hp : 0 < p) :
    ((x+1) % p = x % p + 1 ∧ (x+1) / p = x / p) ∨
    (x % p + 1 = p ∧ (x+1) % p = 0 ∧ (x+1) / p = x / p + 1) := by
  have h := Nat.div_add_mod x p
  have hr := Nat.mod_lt x hp
  rcases Nat.lt_or_ge (x % p + 1) p with h1 | h1
  · left
    have e : x + 1 = (x/p)*p + (x%p+1) := by rw [Nat.mul_comm]; omega
    rw [e]; exact ⟨(qr p _ _ h1).2, (qr p _ _ h1).1⟩
  · right
    have e : x + 1 = (x/p+1)*p + 0 := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    rw [e]; exact ⟨by omega, (qr p _ _ hp).2, (qr p _ _ hp).1⟩

theorem lo_iff (b x : Nat) (h : x % (b+3) ≤ b) : x ≤ b ↔ x / (b+3) = 0 := by
  constructor
  · intro hx; exact Nat.div_eq_of_lt (by omega)
  · intro hq
    have := Nat.div_add_mod x (b+3)
    rw [hq] at this; omega

theorem hi_iff (s b x : Nat) (h : x % (b+3) ≤ b) : s*(b+3) ≤ x ↔ s ≤ x / (b+3) := by
  rw [Nat.le_div_iff_mul_le (by omega)]

theorem top_band (s b x : Nat) (h : s*(b+3) ≤ x) (h2 : x ≤ s*(b+3)+b) :
    x % (b+3) ≤ b ∧ x / (b+3) = s := by
  have e : x = s*(b+3) + (x - s*(b+3)) := by omega
  have := qr (b+3) s (x - s*(b+3)) (by omega)
  rw [e]; exact ⟨by omega, this.1⟩

theorem a_proper (s b x y : Nat) (h : inV s b x y) :
    (inV s b (x+1) y → aC s b x y ≠ aC s b (x+1) y) ∧
    (inV s b x (y+1) → aC s b x y ≠ aC s b x (y+1)) := by
  unfold inV at *
  have hx := succ_qr (b+3) x (by omega)
  have hy := succ_qr (b+3) y (by omega)
  have rx := Nat.mod_lt x (show 0 < b+3 by omega)
  have ry := Nat.mod_lt y (show 0 < b+3 by omega)
  constructor
  · intro h'
    unfold aC ofs; rw [Ne, cast_eq_iff]
    rcases hx with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩ <;> rw [e1, e2] <;> split_ifs <;> omega
  · intro h'
    unfold aC ofs; rw [Ne, cast_eq_iff]
    rcases hy with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩ <;> rw [e1, e2] <;> split_ifs <;> omega

theorem a_affine (s b x y : Nat) (h : inV s b x y)
    (hb : (x ≤ b ∨ s*(b+3) ≤ x) ∨ (y ≤ b ∨ s*(b+3) ≤ y) ∨ (x % (b+3) ≤ b ∧ y % (b+3) ≤ b)) :
    (aC s b x y).val = (x + y) % 3 := by
  unfold inV at h
  have bx : (x ≤ b ∨ s*(b+3) ≤ x) → x % (b+3) ≤ b ∧ (x / (b+3) = 0 ∨ s ≤ x / (b+3)) := by
    rintro (h1 | h1)
    · have := Nat.mod_le x (b+3)
      exact ⟨by omega, Or.inl (Nat.div_eq_of_lt (by omega))⟩
    · have := top_band s b x h1 h.1; omega
  have by' : (y ≤ b ∨ s*(b+3) ≤ y) → y % (b+3) ≤ b ∧ (y / (b+3) = 0 ∨ s ≤ y / (b+3)) := by
    rintro (h1 | h1)
    · have := Nat.mod_le y (b+3)
      exact ⟨by omega, Or.inl (Nat.div_eq_of_lt (by omega))⟩
    · have := top_band s b y h1 h.2.1; omega
  unfold aC ofs
  rw [cl_val]
  rcases hb with h1 | h1 | h1
  · have := bx h1; split_ifs <;> omega
  · have := by' h1; split_ifs <;> omega
  · split_ifs <;> omega

def fullC (s b x y : Nat) : Fin 3 :=
  if x % (b+3) ≤ b ∧ y % (b+3) ≤ b ∧ 1 ≤ x / (b+3) ∧ x / (b+3) < s ∧ 1 ≤ y / (b+3) ∧ y / (b+3) < s then
    (if (x / (b+3) + y / (b+3)) % 2 = 0 then cl (x+y+2) else cl (x+y+1))
  else aC s b x y

theorem full_on_J (s b x y : Nat) (h : inJ s b x y) :
    fullC s b x y = if (x / (b+3) + y / (b+3)) % 2 = 0 then cl (x+y+2) else cl (x+y+1) := by
  unfold inJ at h; unfold fullC; rw [if_pos h]

theorem full_off (s b x y : Nat) (h : ¬ inJ s b x y) : fullC s b x y = aC s b x y := by
  unfold inJ at h; unfold fullC; rw [if_neg h]

theorem a_on_J (s b x y : Nat) (h : inJ s b x y) : aC s b x y = cl (x + y) := by
  unfold inJ at h; unfold aC ofs; rw [cast_eq_iff]; split_ifs <;> omega

theorem a_ne_full (s b x y : Nat) (h : inJ s b x y) : aC s b x y ≠ fullC s b x y := by
  rw [a_on_J s b x y h, full_on_J s b x y h]
  split_ifs <;> rw [Ne, cast_eq_iff] <;> omega

def inc (u w : Fin 3) : Nat := if u = w then 0 else 1

def Lr (e : Nat → Nat → Fin 3) (i j : Nat) : Nat := ∑ k ∈ Finset.range i, inc (e k j) (e (k+1) j)

theorem Lr_zero (e : Nat → Nat → Fin 3) (j : Nat) : Lr e 0 j = 0 := by simp [Lr]

theorem Lr_succ (e : Nat → Nat → Fin 3) (i j : Nat) :
    Lr e (i+1) j = Lr e i j + inc (e i j) (e (i+1) j) := Finset.sum_range_succ _ _

theorem inc_le (u w : Fin 3) : inc u w ≤ 1 := by unfold inc; split <;> omega

theorem sq_lemma : ∀ A B C D : Fin 3, (B - A = 0 ∨ B - A = 1) → (D - C = 0 ∨ D - C = 1) →
    (C - A = 0 ∨ C - A = 1) → (D - B = 0 ∨ D - B = 1) →
    inc A C + inc C D = inc A B + inc B D := by
  unfold inc; decide

theorem inc_step : ∀ A B : Fin 3, (B - A = 0 ∨ B - A = 1) → B = A + cl (inc A B) := by
  unfold inc; decide

theorem top_step : ∀ A B T : Fin 3, A = 0 → (B - A = 0 ∨ B - A = 1) → (T - B = 0 ∨ T - B = 1) →
    T = 0 → inc A B = 0 := by
  unfold inc; decide

theorem two_add_cast (k : Nat) (hk : k ≤ 1) :
    ((2 : Fin 3) + cl k = 2 ∧ k = 0) ∨ ((2 : Fin 3) + cl k = 0 ∧ k = 1) := by
  interval_cases k
  · left; exact ⟨by decide, rfl⟩
  · right; exact ⟨by decide, rfl⟩

theorem Lr_mono_i (e : Nat → Nat → Fin 3) (i j k : Nat) : Lr e i j ≤ Lr e (i+k) j := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, Lr_succ]; omega

theorem grid (b : Nat) (e : Nat → Nat → Fin 3)
    (hrow : ∀ i j, i ≤ b+1 → 1 ≤ j → j ≤ b+1 → (e (i+1) j - e i j = 0 ∨ e (i+1) j - e i j = 1))
    (hcol : ∀ i j, 1 ≤ i → i ≤ b+1 → j ≤ b+1 → (e i (j+1) - e i j = 0 ∨ e i (j+1) - e i j = 1))
    (hleft : ∀ j, 1 ≤ j → j ≤ b+1 → e 0 j = 2)
    (htop : ∀ i, 1 ≤ i → i ≤ b+1 → e i (b+2) = 0) :
    (∀ i j, 1 ≤ i → i ≤ b+1 → 1 ≤ j → j ≤ b+1 → (e i j = 0 ∨ e i j = 2)) ∧
    (∀ i j i' j', 1 ≤ i → i ≤ i' → i' ≤ b+1 → 1 ≤ j → j ≤ j' → j' ≤ b+1 →
      e i j = 0 → e i' j' = 0) := by
  have hA : ∀ j, 1 ≤ j → j ≤ b+1 → ∀ i, i ≤ b+2 → e i j = 2 + cl (Lr e i j) := by
    intro j hj1 hj2 i
    induction i with
    | zero => intro _; rw [Lr_zero, hleft j hj1 hj2]; decide
    | succ i ih =>
      intro hi
      rw [Lr_succ, cl_add, ← add_assoc, ← ih (by omega)]
      exact inc_step (e i j) (e (i+1) j) (hrow i j (by omega) hj1 hj2)
  have hB : ∀ j, 1 ≤ j → j+1 ≤ b+1 → ∀ i, i ≤ b+1 →
      Lr e i (j+1) = Lr e i j + inc (e i j) (e i (j+1)) := by
    intro j hj1 hj2 i
    induction i with
    | zero =>
      intro _
      rw [Lr_zero, Lr_zero, hleft j hj1 (by omega), hleft (j+1) (by omega) hj2]
      simp [inc]
    | succ i ih =>
      intro hi
      have hc : e i (j+1) - e i j = 0 ∨ e i (j+1) - e i j = 1 := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; rw [hleft j hj1 (by omega), hleft (j+1) (by omega) hj2]; decide
        · exact hcol i j h0 (by omega) (by omega)
      have sq := sq_lemma (e i j) (e (i+1) j) (e i (j+1)) (e (i+1) (j+1))
        (hrow i j (by omega) hj1 (by omega)) (hrow i (j+1) (by omega) (by omega) hj2) hc
        (hcol (i+1) j (by omega) hi (by omega))
      rw [Lr_succ, Lr_succ, ih (by omega)]
      omega
  have hC : ∀ i, i ≤ b+1 → Lr e i (b+1) ≤ 1 := by
    intro i
    induction i with
    | zero => intro _; rw [Lr_zero]; omega
    | succ i ih =>
      intro hi
      rw [Lr_succ]
      have h1 := ih (by omega)
      rcases Nat.lt_or_ge (Lr e i (b+1)) 1 with h0 | h0
      · have := inc_le (e i (b+1)) (e (i+1) (b+1)); omega
      · have hL : Lr e i (b+1) = 1 := by omega
        have he : e i (b+1) = 0 := by
          rw [hA (b+1) (by omega) le_rfl i (by omega), hL]; decide
        have := top_step (e i (b+1)) (e (i+1) (b+1)) (e (i+1) (b+2)) he
          (hrow i (b+1) (by omega) (by omega) le_rfl) (hcol (i+1) (b+1) (by omega) hi le_rfl)
          (htop (i+1) (by omega) hi)
        omega
  have hD : ∀ i, i ≤ b+1 → ∀ j, 1 ≤ j → ∀ k, j + k ≤ b+1 → Lr e i j ≤ Lr e i (j+k) := by
    intro i hi j hj k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, hB (j+k) (by omega) (by omega) i hi]
      have := ih (by omega)
      omega
  have hL1 : ∀ i j, i ≤ b+1 → 1 ≤ j → j ≤ b+1 → Lr e i j ≤ 1 := by
    intro i j hi hj1 hj2
    have := hD i hi j hj1 (b+1-j) (by omega)
    rw [show j + (b+1-j) = b+1 by omega] at this
    have := hC i hi
    omega
  constructor
  · intro i j hi1 hi2 hj1 hj2
    rw [hA j hj1 hj2 i (by omega)]
    rcases two_add_cast (Lr e i j) (hL1 i j hi2 hj1 hj2) with ⟨h, _⟩ | ⟨h, _⟩
    · right; exact h
    · left; exact h
  · intro i j i' j' hi1 hii hi2 hj1 hjj hj2 h0
    have hLij : Lr e i j = 1 := by
      rw [hA j hj1 (by omega) i (by omega)] at h0
      rcases two_add_cast (Lr e i j) (hL1 i j (by omega) hj1 (by omega)) with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h] at h0; exact absurd h0 (by decide)
      · exact h'
    have m1 := Lr_mono_i e i j (i'-i)
    rw [show i + (i'-i) = i' by omega] at m1
    have m2 := hD i' hi2 j hj1 (j'-j) (by omega)
    rw [show j + (j'-j) = j' by omega] at m2
    have := hL1 i' j' hi2 (by omega) hj2
    rw [hA j' (by omega) hj2 i' (by omega)]
    rw [show Lr e i' j' = 1 by omega]
    decide

theorem grid2 (b : Nat) (e : Nat → Nat → Fin 3)
    (hrow : ∀ i j, i ≤ b+1 → 1 ≤ j → j ≤ b+1 → (e (i+1) j - e i j = 0 ∨ e (i+1) j - e i j = 1))
    (hcol : ∀ i j, 1 ≤ i → i ≤ b+1 → j ≤ b+1 → (e i (j+1) - e i j = 0 ∨ e i (j+1) - e i j = 1))
    (hleft : ∀ j, 1 ≤ j → j ≤ b+1 → e 0 j = 2)
    (htop : ∀ i, 1 ≤ i → i ≤ b+1 → e i (b+2) = 0) :
    (∀ i j, 1 ≤ i → i ≤ b+1 → 1 ≤ j → j ≤ b+1 → (e i j = 0 ∨ e i j = 2)) ∧
    (∀ i j i' j', 1 ≤ i' → i' ≤ i → i ≤ b+1 → 1 ≤ j' → j' ≤ j → j ≤ b+1 →
      e i j = 2 → e i' j' = 2) := by
  obtain ⟨g1, g2⟩ := grid b e hrow hcol hleft htop
  refine ⟨g1, ?_⟩
  intro i j i' j' h1 h2 h3 h4 h5 h6 h7
  rcases g1 i' j' h1 (by omega) h4 (by omega) with h | h
  · have := g2 i' j' i j h1 h2 h3 h4 h5 h6 h
    rw [this] at h7; exact absurd h7 (by decide)
  · exact h

def Prp (s b : Nat) (f : Nat → Nat → Fin 3) : Prop := ∀ x y, inV s b x y →
    (inV s b (x+1) y → f x y ≠ f (x+1) y) ∧ (inV s b x (y+1) → f x y ≠ f x (y+1))

def Off (s b : Nat) (f : Nat → Nat → Fin 3) : Prop :=
  ∀ x y, inV s b x y → ¬ inJ s b x y → f x y = aC s b x y

def Ideal (s b : Nat) (f : Nat → Nat → Fin 3) : Prop :=
  (∀ x y, inJ s b x y → f x y = aC s b x y ∨ f x y = fullC s b x y) ∧
  (∀ x y x' y', inJ s b x y → inJ s b x' y' → x' / (b+3) = x / (b+3) → y' / (b+3) = y / (b+3) →
    ((x / (b+3) + y / (b+3)) % 2 = 0 → x' ≤ x ∧ y' ≤ y) →
    ((x / (b+3) + y / (b+3)) % 2 = 1 → x ≤ x' ∧ y ≤ y') →
    f x y = fullC s b x y → f x' y' = fullC s b x' y')

def Ed (f : Nat → Nat → Fin 3) (x y : Nat) : Fin 3 := f x y - cl (x + y)

theorem diff_aux : ∀ F0 F1 C : Fin 3, F0 ≠ F1 →
    (F1 - (C+1)) - (F0 - C) = 0 ∨ (F1 - (C+1)) - (F0 - C) = 1 := by decide

theorem diff_step (F0 F1 : Fin 3) (m : Nat) (h : F0 ≠ F1) :
    (F1 - cl (m+1)) - (F0 - cl m) = 0 ∨ (F1 - cl (m+1)) - (F0 - cl m) = 1 := by
  rw [cl_add, show cl 1 = 1 from rfl]
  exact diff_aux F0 F1 (cl m) h

theorem crd0 (b u : Nat) : (u*(b+3)+(b+2)) / (b+3) = u ∧ (u*(b+3)+(b+2)) % (b+3) = b+2 :=
  qr (b+3) u (b+2) (by omega)

theorem crd1 (b u i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ b+3) :
    (u*(b+3)+(b+2)+i) / (b+3) = u+1 ∧ (u*(b+3)+(b+2)+i) % (b+3) = i-1 := by
  have e : u*(b+3)+(b+2)+i = (u+1)*(b+3) + (i-1) := by rw [Nat.add_mul, Nat.one_mul]; omega
  rw [e]; exact qr _ _ _ (by omega)

theorem crd_le (s b u i : Nat) (hu : u+2 ≤ s) (hi : i ≤ b+2) : u*(b+3)+(b+2)+i ≤ s*(b+3)+b := by
  have := Nat.mul_le_mul_right (b+3) hu
  rw [Nat.add_mul] at this
  omega

theorem loc (b x u : Nat) (h : x / (b+3) = u+1) : x = u*(b+3) + (b+2) + (x % (b+3) + 1) := by
  have h1 := Nat.div_add_mod x (b+3)
  rw [h, Nat.mul_add, Nat.mul_one, Nat.mul_comm] at h1
  omega

theorem aC_eval (s b x y q1 r1 q2 r2 : Nat) (h1 : x / (b+3) = q1) (h2 : x % (b+3) = r1)
    (h3 : y / (b+3) = q2) (h4 : y % (b+3) = r2) :
    aC s b x y = cl (x + y + (if b < r1 ∧ r2 ≤ b ∧ 1 ≤ q2 ∧ q2 < s ∧ (q1 + q2) % 2 = 1 then r1 - b
      else if b < r2 ∧ r1 ≤ b ∧ 1 ≤ q1 ∧ q1 < s ∧ (q1 + q2) % 2 = 1 then r2 - b else 0)) := by
  unfold aC ofs; rw [h1, h2, h3, h4]

theorem juncA (s b : Nat) (f : Nat → Nat → Fin 3) (hP : Prp s b f) (hO : Off s b f)
    (u1 u2 : Nat) (hu1 : u1+2 ≤ s) (hu2 : u2+2 ≤ s) (hpar : (u1 + u2) % 2 = 0) :
    (∀ i j, 1 ≤ i → i ≤ b+1 → 1 ≤ j → j ≤ b+1 →
      (Ed f (u1*(b+3)+(b+2)+i) (u2*(b+3)+(b+2)+j) = 0 ∨
       Ed f (u1*(b+3)+(b+2)+i) (u2*(b+3)+(b+2)+j) = 2)) ∧
    (∀ i j i' j', 1 ≤ i' → i' ≤ i → i ≤ b+1 → 1 ≤ j' → j' ≤ j → j ≤ b+1 →
      Ed f (u1*(b+3)+(b+2)+i) (u2*(b+3)+(b+2)+j) = 2 →
      Ed f (u1*(b+3)+(b+2)+i') (u2*(b+3)+(b+2)+j') = 2) := by
  apply grid2 b (fun i j => Ed f (u1*(b+3)+(b+2)+i) (u2*(b+3)+(b+2)+j))
  · intro i j hi hj1 hj2
    have cy := crd1 b u2 j hj1 (by omega)
    have hV : inV s b (u1*(b+3)+(b+2)+i) (u2*(b+3)+(b+2)+j) := by
      unfold inV; refine ⟨crd_le s b u1 i hu1 (by omega), crd_le s b u2 j hu2 (by omega), ?_⟩; omega
    have hV' : inV s b (u1*(b+3)+(b+2)+i+1) (u2*(b+3)+(b+2)+j) := by
      unfold inV
      refine ⟨by have := crd_le s b u1 (i+1) hu1 (by omega); omega,
        crd_le s b u2 j hu2 (by omega), ?_⟩; omega
    have hne := (hP _ _ hV).1 hV'
    show Ed f _ _ - Ed f _ _ = 0 ∨ Ed f _ _ - Ed f _ _ = 1
    unfold Ed
    rw [show u1*(b+3)+(b+2)+(i+1) = u1*(b+3)+(b+2)+i+1 by omega,
      show u1*(b+3)+(b+2)+i+1+(u2*(b+3)+(b+2)+j) = u1*(b+3)+(b+2)+i+(u2*(b+3)+(b+2)+j)+1 by omega]
    exact diff_step _ _ _ hne
  · intro i j hi1 hi2 hj
    have cx := crd1 b u1 i hi1 (by omega)
    have hV : inV s b (u1*(b+3)+(b+2)+i) (u2*(b+3)+(b+2)+j) := by
      unfold inV; refine ⟨crd_le s b u1 i hu1 (by omega), crd_le s b u2 j hu2 (by omega), ?_⟩; omega
    have hV' : inV s b (u1*(b+3)+(b+2)+i) (u2*(b+3)+(b+2)+j+1) := by
      unfold inV
      refine ⟨crd_le s b u1 i hu1 (by omega),
        by have := crd_le s b u2 (j+1) hu2 (by omega); omega, ?_⟩; omega
    have hne := (hP _ _ hV).2 hV'
    show Ed f _ _ - Ed f _ _ = 0 ∨ Ed f _ _ - Ed f _ _ = 1
    unfold Ed
    rw [show u2*(b+3)+(b+2)+(j+1) = u2*(b+3)+(b+2)+j+1 by omega,
      show u1*(b+3)+(b+2)+i+(u2*(b+3)+(b+2)+j+1) = u1*(b+3)+(b+2)+i+(u2*(b+3)+(b+2)+j)+1 by omega]
    exact diff_step _ _ _ hne
  · intro j hj1 hj2
    have cx := crd0 b u1
    have cy := crd1 b u2 j hj1 (by omega)
    have hV : inV s b (u1*(b+3)+(b+2)) (u2*(b+3)+(b+2)+j) := by
      unfold inV
      refine ⟨by have := crd_le s b u1 0 hu1 (by omega); omega, crd_le s b u2 j hu2 (by omega), ?_⟩
      omega
    have hJ : ¬ inJ s b (u1*(b+3)+(b+2)) (u2*(b+3)+(b+2)+j) := by unfold inJ; omega
    show Ed f _ _ = 2
    unfold Ed
    rw [Nat.add_zero, hO _ _ hV hJ, aC_eval s b _ _ _ _ _ _ cx.1 cx.2 cy.1 cy.2, if_pos (by omega),
      show b+2-b = 2 by omega, cl_add, add_sub_cancel_left]
    rfl
  · intro i hi1 hi2
    have cx := crd1 b u1 i hi1 (by omega)
    have cy := crd1 b u2 (b+2) (by omega) (by omega)
    have hV : inV s b (u1*(b+3)+(b+2)+i) (u2*(b+3)+(b+2)+(b+2)) := by
      unfold inV
      refine ⟨crd_le s b u1 i hu1 (by omega), crd_le s b u2 (b+2) hu2 (by omega), ?_⟩
      omega
    have hJ : ¬ inJ s b (u1*(b+3)+(b+2)+i) (u2*(b+3)+(b+2)+(b+2)) := by unfold inJ; omega
    show Ed f _ _ = 0
    unfold Ed
    rw [hO _ _ hV hJ, aC_eval s b _ _ _ _ _ _ cx.1 cx.2 cy.1 cy.2, if_neg (by omega), if_neg (by omega),
      Nat.add_zero, sub_self]

theorem juncB (s b : Nat) (f : Nat → Nat → Fin 3) (hP : Prp s b f) (hO : Off s b f)
    (u1 u2 : Nat) (hu1 : u1+2 ≤ s) (hu2 : u2+2 ≤ s) (hpar : (u1 + u2) % 2 = 1) :
    (∀ i j, 1 ≤ i → i ≤ b+1 → 1 ≤ j → j ≤ b+1 →
      (Ed f (u1*(b+3)+(b+2)+i) (u2*(b+3)+(b+2)+j) = 0 ∨
       Ed f (u1*(b+3)+(b+2)+i) (u2*(b+3)+(b+2)+j) = 1)) ∧
    (∀ i j i' j', 1 ≤ i → i ≤ i' → i' ≤ b+1 → 1 ≤ j → j ≤ j' → j' ≤ b+1 →
      Ed f (u1*(b+3)+(b+2)+i) (u2*(b+3)+(b+2)+j) = 1 →
      Ed f (u1*(b+3)+(b+2)+i') (u2*(b+3)+(b+2)+j') = 1) := by
  have G := grid2 b (fun i j => -Ed f (u1*(b+3)+(b+2)+(b+2-i)) (u2*(b+3)+(b+2)+(b+2-j)))
    (by
      intro i j hi hj1 hj2
      have cy := crd1 b u2 (b+2-j) (by omega) (by omega)
      have hV : inV s b (u1*(b+3)+(b+2)+(b+1-i)) (u2*(b+3)+(b+2)+(b+2-j)) := by
        unfold inV
        refine ⟨crd_le s b u1 _ hu1 (by omega), crd_le s b u2 _ hu2 (by omega), ?_⟩; omega
      have hV' : inV s b (u1*(b+3)+(b+2)+(b+1-i)+1) (u2*(b+3)+(b+2)+(b+2-j)) := by
        unfold inV
        refine ⟨by have := crd_le s b u1 (b+2-i) hu1 (by omega); omega,
          crd_le s b u2 _ hu2 (by omega), ?_⟩; omega
      have hne := (hP _ _ hV).1 hV'
      show -Ed f _ _ - -Ed f _ _ = 0 ∨ -Ed f _ _ - -Ed f _ _ = 1
      rw [neg_sub_neg]
      unfold Ed
      rw [show u1*(b+3)+(b+2)+(b+2-(i+1)) = u1*(b+3)+(b+2)+(b+1-i) by omega,
        show u1*(b+3)+(b+2)+(b+2-i) = u1*(b+3)+(b+2)+(b+1-i)+1 by omega,
        show u1*(b+3)+(b+2)+(b+1-i)+1+(u2*(b+3)+(b+2)+(b+2-j)) =
          u1*(b+3)+(b+2)+(b+1-i)+(u2*(b+3)+(b+2)+(b+2-j))+1 by omega]
      exact diff_step _ _ _ hne)
    (by
      intro i j hi1 hi2 hj
      have cx := crd1 b u1 (b+2-i) (by omega) (by omega)
      have hV : inV s b (u1*(b+3)+(b+2)+(b+2-i)) (u2*(b+3)+(b+2)+(b+1-j)) := by
        unfold inV
        refine ⟨crd_le s b u1 _ hu1 (by omega), crd_le s b u2 _ hu2 (by omega), ?_⟩; omega
      have hV' : inV s b (u1*(b+3)+(b+2)+(b+2-i)) (u2*(b+3)+(b+2)+(b+1-j)+1) := by
        unfold inV
        refine ⟨crd_le s b u1 _ hu1 (by omega),
          by have := crd_le s b u2 (b+2-j) hu2 (by omega); omega, ?_⟩; omega
      have hne := (hP _ _ hV).2 hV'
      show -Ed f _ _ - -Ed f _ _ = 0 ∨ -Ed f _ _ - -Ed f _ _ = 1
      rw [neg_sub_neg]
      unfold Ed
      rw [show u2*(b+3)+(b+2)+(b+2-(j+1)) = u2*(b+3)+(b+2)+(b+1-j) by omega,
        show u2*(b+3)+(b+2)+(b+2-j) = u2*(b+3)+(b+2)+(b+1-j)+1 by omega,
        show u1*(b+3)+(b+2)+(b+2-i)+(u2*(b+3)+(b+2)+(b+1-j)+1) =
          u1*(b+3)+(b+2)+(b+2-i)+(u2*(b+3)+(b+2)+(b+1-j))+1 by omega]
      exact diff_step _ _ _ hne)
    (by
      intro j hj1 hj2
      have cx := crd1 b u1 (b+2-0) (by omega) (by omega)
      have cy := crd1 b u2 (b+2-j) (by omega) (by omega)
      have hV : inV s b (u1*(b+3)+(b+2)+(b+2-0)) (u2*(b+3)+(b+2)+(b+2-j)) := by
        unfold inV
        refine ⟨crd_le s b u1 _ hu1 (by omega), crd_le s b u2 _ hu2 (by omega), ?_⟩; omega
      have hJ : ¬ inJ s b (u1*(b+3)+(b+2)+(b+2-0)) (u2*(b+3)+(b+2)+(b+2-j)) := by unfold inJ; omega
      show -Ed f _ _ = 2
      unfold Ed
      rw [hO _ _ hV hJ, aC_eval s b _ _ _ _ _ _ cx.1 cx.2 cy.1 cy.2, if_pos (by omega),
        show b+2-0-1-b = 1 by omega, cl_add, add_sub_cancel_left]
      rfl)
    (by
      intro i hi1 hi2
      have cx := crd1 b u1 (b+2-i) (by omega) (by omega)
      have cy := crd0 b u2
      have hV : inV s b (u1*(b+3)+(b+2)+(b+2-i)) (u2*(b+3)+(b+2)) := by
        unfold inV
        refine ⟨crd_le s b u1 _ hu1 (by omega),
          by have := crd_le s b u2 0 hu2 (by omega); omega, ?_⟩; omega
      have hJ : ¬ inJ s b (u1*(b+3)+(b+2)+(b+2-i)) (u2*(b+3)+(b+2)) := by
        unfold inJ; omega
      show -Ed f _ _ = 0
      rw [show u2*(b+3)+(b+2)+(b+2-(b+2)) = u2*(b+3)+(b+2) by omega]
      unfold Ed
      rw [hO _ _ hV hJ, aC_eval s b _ _ _ _ _ _ cx.1 cx.2 cy.1 cy.2, if_neg (by omega), if_neg (by omega),
        Nat.add_zero, sub_self, neg_zero])
  obtain ⟨g1, g2⟩ := G
  constructor
  · intro i j hi1 hi2 hj1 hj2
    have h := g1 (b+2-i) (b+2-j) (by omega) (by omega) (by omega) (by omega)
    simp only [show b+2-(b+2-i) = i by omega, show b+2-(b+2-j) = j by omega] at h
    rcases h with h | h
    · left; rw [neg_eq_zero] at h; exact h
    · right; rw [neg_eq_iff_eq_neg] at h; rw [h]; decide
  · intro i j i' j' hi1 hii hi2 hj1 hjj hj2 h7
    have h := g2 (b+2-i) (b+2-j) (b+2-i') (b+2-j') (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    simp only [show b+2-(b+2-i) = i by omega, show b+2-(b+2-j) = j by omega,
      show b+2-(b+2-i') = i' by omega, show b+2-(b+2-j') = j' by omega] at h
    rw [h7] at h
    have h' := h (by decide)
    rw [neg_eq_iff_eq_neg] at h'; rw [h']; decide

theorem aJ_iff (s b : Nat) (f : Nat → Nat → Fin 3) (x y : Nat) (h : inJ s b x y) :
    f x y = aC s b x y ↔ Ed f x y = 0 := by
  rw [a_on_J s b x y h, Ed, sub_eq_zero]

theorem fJ_iffA (s b : Nat) (f : Nat → Nat → Fin 3) (x y : Nat) (h : inJ s b x y)
    (hp : (x / (b+3) + y / (b+3)) % 2 = 0) : f x y = fullC s b x y ↔ Ed f x y = 2 := by
  rw [full_on_J s b x y h, if_pos hp, Ed, sub_eq_iff_eq_add, cl_add, show cl 2 = 2 from rfl, add_comm]

theorem fJ_iffB (s b : Nat) (f : Nat → Nat → Fin 3) (x y : Nat) (h : inJ s b x y)
    (hp : (x / (b+3) + y / (b+3)) % 2 = 1) : f x y = fullC s b x y ↔ Ed f x y = 1 := by
  rw [full_on_J s b x y h, if_neg (by omega), Ed, sub_eq_iff_eq_add, cl_add, show cl 1 = 1 from rfl, add_comm]

theorem fits_char (s b : Nat) (f : Nat → Nat → Fin 3) (hP : Prp s b f) (hO : Off s b f) :
    Ideal s b f := by
  constructor
  · intro x y hJ
    have hJ' := hJ
    unfold inJ at hJ'
    have hx := loc b x (x / (b+3) - 1) (by omega)
    have hy := loc b y (y / (b+3) - 1) (by omega)
    rcases Nat.mod_two_eq_zero_or_one (x / (b+3) - 1 + (y / (b+3) - 1)) with hp | hp
    · have h := (juncA s b f hP hO (x / (b+3) - 1) (y / (b+3) - 1) (by omega) (by omega) hp).1
        (x % (b+3) + 1) (y % (b+3) + 1) (by omega) (by omega) (by omega) (by omega)
      rw [← hx, ← hy] at h
      rcases h with h | h
      · left; exact (aJ_iff s b f x y hJ).2 h
      · right; exact (fJ_iffA s b f x y hJ (by omega)).2 h
    · have h := (juncB s b f hP hO (x / (b+3) - 1) (y / (b+3) - 1) (by omega) (by omega) hp).1
        (x % (b+3) + 1) (y % (b+3) + 1) (by omega) (by omega) (by omega) (by omega)
      rw [← hx, ← hy] at h
      rcases h with h | h
      · left; exact (aJ_iff s b f x y hJ).2 h
      · right; exact (fJ_iffB s b f x y hJ (by omega)).2 h
  · intro x y x' y' hJ hJ2 ex ey hA hB hf
    have u := hJ
    have u' := hJ2
    unfold inJ at u u'
    have hx := loc b x (x / (b+3) - 1) (by omega)
    have hy := loc b y (y / (b+3) - 1) (by omega)
    have hx' := loc b x' (x / (b+3) - 1) (by omega)
    have hy' := loc b y' (y / (b+3) - 1) (by omega)
    rcases Nat.mod_two_eq_zero_or_one (x / (b+3) - 1 + (y / (b+3) - 1)) with hp | hp
    · have hp' : (x / (b+3) + y / (b+3)) % 2 = 0 := by omega
      have hle := hA hp'
      have e1 := (fJ_iffA s b f x y hJ hp').1 hf
      rw [hx, hy] at e1
      have h := (juncA s b f hP hO (x / (b+3) - 1) (y / (b+3) - 1) (by omega) (by omega) hp).2
        (x % (b+3) + 1) (y % (b+3) + 1) (x' % (b+3) + 1) (y' % (b+3) + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e1
      rw [← hx', ← hy'] at h
      exact (fJ_iffA s b f x' y' hJ2 (by omega)).2 h
    · have hp' : (x / (b+3) + y / (b+3)) % 2 = 1 := by omega
      have hle := hB hp'
      have e1 := (fJ_iffB s b f x y hJ hp').1 hf
      rw [hx, hy] at e1
      have h := (juncB s b f hP hO (x / (b+3) - 1) (y / (b+3) - 1) (by omega) (by omega) hp).2
        (x % (b+3) + 1) (y % (b+3) + 1) (x' % (b+3) + 1) (y' % (b+3) + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e1
      rw [← hx', ← hy'] at h
      exact (fJ_iffB s b f x' y' hJ2 (by omega)).2 h

theorem jn_H (s b x y : Nat) (h1 : inJ s b x y) (h2 : ¬ inJ s b (x+1) y) :
    x % (b+3) = b ∧ (x+1) % (b+3) = b+1 ∧ (x+1) / (b+3) = x / (b+3) := by
  unfold inJ at h1 h2
  rcases succ_qr (b+3) x (by omega) with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
  · omega
  · omega

theorem jn_V (s b x y : Nat) (h1 : inJ s b x y) (h2 : ¬ inJ s b x (y+1)) :
    y % (b+3) = b ∧ (y+1) % (b+3) = b+1 ∧ (y+1) / (b+3) = y / (b+3) := by
  unfold inJ at h1 h2
  rcases succ_qr (b+3) y (by omega) with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
  · omega
  · omega

theorem nj_H (s b x y : Nat) (h1 : ¬ inJ s b x y) (h2 : inJ s b (x+1) y) :
    x % (b+3) = b+2 ∧ (x+1) % (b+3) = 0 ∧ (x+1) / (b+3) = x / (b+3) + 1 := by
  unfold inJ at h1 h2
  rcases succ_qr (b+3) x (by omega) with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
  · omega
  · omega

theorem nj_V (s b x y : Nat) (h1 : ¬ inJ s b x y) (h2 : inJ s b x (y+1)) :
    y % (b+3) = b+2 ∧ (y+1) % (b+3) = 0 ∧ (y+1) / (b+3) = y / (b+3) + 1 := by
  unfold inJ at h1 h2
  rcases succ_qr (b+3) y (by omega) with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
  · omega
  · omega

theorem full_properH (s b x y : Nat) (hV : inV s b x y) (hV2 : inV s b (x+1) y) :
    fullC s b x y ≠ fullC s b (x+1) y := by
  by_cases h1 : inJ s b x y <;> by_cases h2 : inJ s b (x+1) y
  · have q : (x+1) / (b+3) = x / (b+3) := by
      unfold inJ at h1 h2
      rcases succ_qr (b+3) x (by omega) with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
      · exact e2
      · omega
    rw [full_on_J s b x y h1, full_on_J s b (x+1) y h2, q]
    split_ifs <;> simp only [Ne, cast_eq_iff] <;> omega
  · obtain ⟨e1, e2, e3⟩ := jn_H s b x y h1 h2
    rw [full_on_J s b x y h1, full_off s b (x+1) y h2, aC_eval s b (x+1) y _ _ _ _ e3 e2 rfl rfl]
    unfold inJ at h1
    split_ifs <;> simp only [Ne, cast_eq_iff] <;> omega
  · obtain ⟨e1, e2, e3⟩ := nj_H s b x y h1 h2
    rw [full_off s b x y h1, full_on_J s b (x+1) y h2, aC_eval s b x y _ _ _ _ rfl e1 rfl rfl, e3]
    unfold inJ at h2
    split_ifs <;> simp only [Ne, cast_eq_iff] <;> omega
  · rw [full_off s b x y h1, full_off s b (x+1) y h2]
    exact (a_proper s b x y hV).1 hV2

theorem full_properV (s b x y : Nat) (hV : inV s b x y) (hV2 : inV s b x (y+1)) :
    fullC s b x y ≠ fullC s b x (y+1) := by
  by_cases h1 : inJ s b x y <;> by_cases h2 : inJ s b x (y+1)
  · have q : (y+1) / (b+3) = y / (b+3) := by
      unfold inJ at h1 h2
      rcases succ_qr (b+3) y (by omega) with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
      · exact e2
      · omega
    rw [full_on_J s b x y h1, full_on_J s b x (y+1) h2, q]
    split_ifs <;> simp only [Ne, cast_eq_iff] <;> omega
  · obtain ⟨e1, e2, e3⟩ := jn_V s b x y h1 h2
    rw [full_on_J s b x y h1, full_off s b x (y+1) h2, aC_eval s b x (y+1) _ _ _ _ rfl rfl e3 e2]
    unfold inJ at h1
    split_ifs <;> simp only [Ne, cast_eq_iff] <;> omega
  · obtain ⟨e1, e2, e3⟩ := nj_V s b x y h1 h2
    rw [full_off s b x y h1, full_on_J s b x (y+1) h2, aC_eval s b x y _ _ _ _ rfl rfl rfl e1, e3]
    unfold inJ at h2
    split_ifs <;> simp only [Ne, cast_eq_iff] <;> omega
  · rw [full_off s b x y h1, full_off s b x (y+1) h2]
    exact (a_proper s b x y hV).2 hV2

theorem af_H (s b x y : Nat) (hV : inV s b x y) (hV2 : inV s b (x+1) y)
    (hn : ¬ (inJ s b x y ∧ inJ s b (x+1) y ∧ (x / (b+3) + y / (b+3)) % 2 = 0)) :
    aC s b x y ≠ fullC s b (x+1) y := by
  by_cases h2 : inJ s b (x+1) y
  · by_cases h1 : inJ s b x y
    · have hp : ¬ (x / (b+3) + y / (b+3)) % 2 = 0 := fun h => hn ⟨h1, h2, h⟩
      have q : (x+1) / (b+3) = x / (b+3) := by
        unfold inJ at h1 h2
        rcases succ_qr (b+3) x (by omega) with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
        · exact e2
        · omega
      rw [a_on_J s b x y h1, full_on_J s b (x+1) y h2, q, if_neg hp, Ne, cast_eq_iff]
      omega
    · obtain ⟨e1, e2, e3⟩ := nj_H s b x y h1 h2
      rw [full_on_J s b (x+1) y h2, aC_eval s b x y _ _ _ _ rfl e1 rfl rfl, e3]
      unfold inJ at h2
      split_ifs <;> simp only [Ne, cast_eq_iff] <;> omega
  · rw [full_off s b (x+1) y h2]
    exact (a_proper s b x y hV).1 hV2

theorem af_V (s b x y : Nat) (hV : inV s b x y) (hV2 : inV s b x (y+1))
    (hn : ¬ (inJ s b x y ∧ inJ s b x (y+1) ∧ (x / (b+3) + y / (b+3)) % 2 = 0)) :
    aC s b x y ≠ fullC s b x (y+1) := by
  by_cases h2 : inJ s b x (y+1)
  · by_cases h1 : inJ s b x y
    · have hp : ¬ (x / (b+3) + y / (b+3)) % 2 = 0 := fun h => hn ⟨h1, h2, h⟩
      have q : (y+1) / (b+3) = y / (b+3) := by
        unfold inJ at h1 h2
        rcases succ_qr (b+3) y (by omega) with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
        · exact e2
        · omega
      rw [a_on_J s b x y h1, full_on_J s b x (y+1) h2, q, if_neg hp, Ne, cast_eq_iff]
      omega
    · obtain ⟨e1, e2, e3⟩ := nj_V s b x y h1 h2
      rw [full_on_J s b x (y+1) h2, aC_eval s b x y _ _ _ _ rfl rfl rfl e1, e3]
      unfold inJ at h2
      split_ifs <;> simp only [Ne, cast_eq_iff] <;> omega
  · rw [full_off s b x (y+1) h2]
    exact (a_proper s b x y hV).2 hV2

theorem fa_H (s b x y : Nat) (hV : inV s b x y) (hV2 : inV s b (x+1) y)
    (hn : ¬ (inJ s b x y ∧ inJ s b (x+1) y ∧ (x / (b+3) + y / (b+3)) % 2 = 1)) :
    fullC s b x y ≠ aC s b (x+1) y := by
  by_cases h1 : inJ s b x y
  · by_cases h2 : inJ s b (x+1) y
    · have hp : ¬ (x / (b+3) + y / (b+3)) % 2 = 1 := fun h => hn ⟨h1, h2, h⟩
      rw [full_on_J s b x y h1, a_on_J s b (x+1) y h2, if_pos (by omega), Ne, cast_eq_iff]
      omega
    · obtain ⟨e1, e2, e3⟩ := jn_H s b x y h1 h2
      rw [full_on_J s b x y h1, aC_eval s b (x+1) y _ _ _ _ e3 e2 rfl rfl]
      unfold inJ at h1
      split_ifs <;> simp only [Ne, cast_eq_iff] <;> omega
  · rw [full_off s b x y h1]
    exact (a_proper s b x y hV).1 hV2

theorem fa_V (s b x y : Nat) (hV : inV s b x y) (hV2 : inV s b x (y+1))
    (hn : ¬ (inJ s b x y ∧ inJ s b x (y+1) ∧ (x / (b+3) + y / (b+3)) % 2 = 1)) :
    fullC s b x y ≠ aC s b x (y+1) := by
  by_cases h1 : inJ s b x y
  · by_cases h2 : inJ s b x (y+1)
    · have hp : ¬ (x / (b+3) + y / (b+3)) % 2 = 1 := fun h => hn ⟨h1, h2, h⟩
      rw [full_on_J s b x y h1, a_on_J s b x (y+1) h2, if_pos (by omega), Ne, cast_eq_iff]
      omega
    · obtain ⟨e1, e2, e3⟩ := jn_V s b x y h1 h2
      rw [full_on_J s b x y h1, aC_eval s b x (y+1) _ _ _ _ rfl rfl e3 e2]
      unfold inJ at h1
      split_ifs <;> simp only [Ne, cast_eq_iff] <;> omega
  · rw [full_off s b x y h1]
    exact (a_proper s b x y hV).2 hV2

theorem jj_H (s b x y : Nat) (h1 : inJ s b x y) (h2 : inJ s b (x+1) y) : (x+1) / (b+3) = x / (b+3) := by
  unfold inJ at h1 h2
  rcases succ_qr (b+3) x (by omega) with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
  · exact e2
  · omega

theorem jj_V (s b x y : Nat) (h1 : inJ s b x y) (h2 : inJ s b x (y+1)) : (y+1) / (b+3) = y / (b+3) := by
  unfold inJ at h1 h2
  rcases succ_qr (b+3) y (by omega) with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
  · exact e2
  · omega

theorem val2 (s b : Nat) (g : Nat → Nat → Fin 3) (hO : Off s b g) (hI : Ideal s b g) (x y : Nat)
    (hV : inV s b x y) : g x y = aC s b x y ∨ g x y = fullC s b x y := by
  by_cases h : inJ s b x y
  · exact hI.1 x y h
  · exact Or.inl (hO x y hV h)

theorem ideal_proper (s b : Nat) (g : Nat → Nat → Fin 3) (hO : Off s b g) (hI : Ideal s b g) :
    Prp s b g := by
  intro x y hV
  constructor
  · intro hV2
    rcases val2 s b g hO hI x y hV with e1 | e1 <;> rcases val2 s b g hO hI (x+1) y hV2 with e2 | e2 <;>
      rw [e1, e2]
    · exact (a_proper s b x y hV).1 hV2
    · intro heq
      by_cases hc : inJ s b x y ∧ inJ s b (x+1) y ∧ (x / (b+3) + y / (b+3)) % 2 = 0
      · obtain ⟨h1, h2, h3⟩ := hc
        have q := jj_H s b x y h1 h2
        have := hI.2 (x+1) y x y h2 h1 q.symm rfl (fun _ => ⟨by omega, le_rfl⟩)
          (fun h => by rw [q] at h; omega) e2
        rw [e1] at this
        exact a_ne_full s b x y h1 this
      · exact af_H s b x y hV hV2 hc heq
    · intro heq
      by_cases hc : inJ s b x y ∧ inJ s b (x+1) y ∧ (x / (b+3) + y / (b+3)) % 2 = 1
      · obtain ⟨h1, h2, h3⟩ := hc
        have q := jj_H s b x y h1 h2
        have := hI.2 x y (x+1) y h1 h2 q rfl (fun h => by omega) (fun _ => ⟨by omega, le_rfl⟩) e1
        rw [e2] at this
        exact a_ne_full s b (x+1) y h2 this
      · exact fa_H s b x y hV hV2 hc heq
    · exact full_properH s b x y hV hV2
  · intro hV2
    rcases val2 s b g hO hI x y hV with e1 | e1 <;> rcases val2 s b g hO hI x (y+1) hV2 with e2 | e2 <;>
      rw [e1, e2]
    · exact (a_proper s b x y hV).2 hV2
    · intro heq
      by_cases hc : inJ s b x y ∧ inJ s b x (y+1) ∧ (x / (b+3) + y / (b+3)) % 2 = 0
      · obtain ⟨h1, h2, h3⟩ := hc
        have q := jj_V s b x y h1 h2
        have := hI.2 x (y+1) x y h2 h1 rfl q.symm (fun _ => ⟨le_rfl, by omega⟩)
          (fun h => by rw [q] at h; omega) e2
        rw [e1] at this
        exact a_ne_full s b x y h1 this
      · exact af_V s b x y hV hV2 hc heq
    · intro heq
      by_cases hc : inJ s b x y ∧ inJ s b x (y+1) ∧ (x / (b+3) + y / (b+3)) % 2 = 1
      · obtain ⟨h1, h2, h3⟩ := hc
        have q := jj_V s b x y h1 h2
        have := hI.2 x y x (y+1) h1 h2 rfl q (fun h => by omega) (fun _ => ⟨le_rfl, by omega⟩) e1
        rw [e2] at this
        exact a_ne_full s b x (y+1) h2 this
      · exact fa_V s b x y hV hV2 hc heq
    · exact full_properV s b x y hV hV2

theorem fits_iff (s b : Nat) (f : Nat → Nat → Fin 3) (hO : Off s b f) : Prp s b f ↔ Ideal s b f :=
  ⟨fun h => fits_char s b f h hO, fun h => ideal_proper s b f hO h⟩

def wsum (st : Fin 3 → Fin 3 → Int) (f : Nat → Nat → Fin 3) (X Y : Nat) : Int :=
  ∑ i ∈ Finset.range 3, (st (f (X+i) Y) (f (X+i+1) Y) + st (f (X+3) (Y+i)) (f (X+3) (Y+i+1)) -
      st (f (X+i) (Y+3)) (f (X+i+1) (Y+3)) - st (f X (Y+i)) (f X (Y+i+1)))

theorem wind_gen (s b : Nat) (st : Fin 3 → Fin 3 → Int)
    (hst : ∀ A F : Fin 3, F ≠ A → st A F + st F A = 0)
    (f : Nat → Nat → Fin 3) (hP : Prp s b f) (hO : Off s b f) (X Y h1 h2 : Nat)
    (hx0 : X / (b+3) = h1) (rx0 : X % (b+3) = b) (hx1 : (X+1) / (b+3) = h1) (rx1 : (X+1) % (b+3) = b+1)
    (hx2 : (X+2) / (b+3) = h1) (rx2 : (X+2) % (b+3) = b+2)
    (hx3 : (X+3) / (b+3) = h1+1) (rx3 : (X+3) % (b+3) = 0)
    (hy0 : Y / (b+3) = h2) (ry0 : Y % (b+3) = b) (hy1 : (Y+1) / (b+3) = h2) (ry1 : (Y+1) % (b+3) = b+1)
    (hy2 : (Y+2) / (b+3) = h2) (ry2 : (Y+2) % (b+3) = b+2)
    (hy3 : (Y+3) / (b+3) = h2+1) (ry3 : (Y+3) % (b+3) = 0)
    (hX : X+3 ≤ s*(b+3)+b) (hY : Y+3 ≤ s*(b+3)+b) :
    wsum st f X Y = wsum st (aC s b) X Y := by
  have hO' : ∀ x y, inV s b x y → ¬ inJ s b x y → f x y = aC s b x y := hO
  have cBL : st (f X Y) (aC s b (X+1) Y) - st (f X Y) (aC s b X (Y+1)) =
      st (aC s b X Y) (aC s b (X+1) Y) - st (aC s b X Y) (aC s b X (Y+1)) := by
    by_cases hJ : inJ s b X Y
    · have e : aC s b (X+1) Y = aC s b X (Y+1) := by
        unfold inJ at hJ
        rw [aC_eval s b _ _ _ _ _ _ hx1 rx1 hy0 ry0, aC_eval s b _ _ _ _ _ _ hx0 rx0 hy1 ry1, cast_eq_iff]
        split_ifs <;> omega
      rw [e, sub_self, sub_self]
    · rw [hO' X Y (by unfold inV; omega) hJ]
  have cBR : st (aC s b (X+2) Y) (f (X+3) Y) + st (f (X+3) Y) (aC s b (X+3) (Y+1)) =
      st (aC s b (X+2) Y) (aC s b (X+3) Y) + st (aC s b (X+3) Y) (aC s b (X+3) (Y+1)) := by
    by_cases hJ : inJ s b (X+3) Y
    · have e : aC s b (X+3) (Y+1) = aC s b (X+2) Y := by
        unfold inJ at hJ
        rw [aC_eval s b _ _ _ _ _ _ hx3 rx3 hy1 ry1, aC_eval s b _ _ _ _ _ _ hx2 rx2 hy0 ry0, cast_eq_iff]
        split_ifs <;> omega
      rw [e]
      have hV : inV s b (X+2) Y := by unfold inV; omega
      have hV' : inV s b (X+3) Y := by unfold inV; omega
      have p0 : f (X+2) Y ≠ f (X+3) Y := (hP (X+2) Y hV).1 hV'
      rw [hO' (X+2) Y hV (by unfold inJ; omega)] at p0
      have p2 : aC s b (X+2) Y ≠ aC s b (X+3) Y := (a_proper s b (X+2) Y hV).1 hV'
      have q1 := hst _ _ (fun h => p0 h.symm)
      have q2 := hst _ _ (fun h => p2 h.symm)
      linarith
    · rw [hO' (X+3) Y (by unfold inV; omega) hJ]
  have cTR : st (aC s b (X+3) (Y+2)) (f (X+3) (Y+3)) - st (aC s b (X+2) (Y+3)) (f (X+3) (Y+3)) =
      st (aC s b (X+3) (Y+2)) (aC s b (X+3) (Y+3)) - st (aC s b (X+2) (Y+3)) (aC s b (X+3) (Y+3)) := by
    by_cases hJ : inJ s b (X+3) (Y+3)
    · have e : aC s b (X+3) (Y+2) = aC s b (X+2) (Y+3) := by
        unfold inJ at hJ
        rw [aC_eval s b _ _ _ _ _ _ hx3 rx3 hy2 ry2, aC_eval s b _ _ _ _ _ _ hx2 rx2 hy3 ry3, cast_eq_iff]
        split_ifs <;> omega
      rw [e, sub_self, sub_self]
    · rw [hO' (X+3) (Y+3) (by unfold inV; omega) hJ]
  have cTL : st (f X (Y+3)) (aC s b (X+1) (Y+3)) + st (aC s b X (Y+2)) (f X (Y+3)) =
      st (aC s b X (Y+3)) (aC s b (X+1) (Y+3)) + st (aC s b X (Y+2)) (aC s b X (Y+3)) := by
    by_cases hJ : inJ s b X (Y+3)
    · have e : aC s b X (Y+2) = aC s b (X+1) (Y+3) := by
        unfold inJ at hJ
        rw [aC_eval s b _ _ _ _ _ _ hx0 rx0 hy2 ry2, aC_eval s b _ _ _ _ _ _ hx1 rx1 hy3 ry3, cast_eq_iff]
        split_ifs <;> omega
      have hV : inV s b X (Y+2) := by unfold inV; omega
      have hV' : inV s b X (Y+3) := by unfold inV; omega
      have p0 : f X (Y+2) ≠ f X (Y+3) := (hP X (Y+2) hV).2 hV'
      rw [hO' X (Y+2) hV (by unfold inJ; omega)] at p0
      have p2 : aC s b X (Y+2) ≠ aC s b X (Y+3) := (a_proper s b X (Y+2) hV).2 hV'
      rw [e] at p0 p2 ⊢
      have q1 := hst _ _ p0
      have q2 := hst _ _ p2
      linarith
    · rw [hO' X (Y+3) (by unfold inV; omega) hJ]
  unfold wsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, Nat.add_assoc,
    Nat.reduceAdd]
  simp (disch := first | (unfold inV; omega) | (unfold inJ; omega)) only [hO']
  linarith

theorem qr3 (b q : Nat) : (q*(b+3)+b+3) / (b+3) = q+1 ∧ (q*(b+3)+b+3) % (b+3) = 0 := by
  have e : q*(b+3)+b+3 = (q+1)*(b+3)+0 := by rw [Nat.add_mul]; omega
  rw [e]; exact qr _ _ _ (by omega)

theorem qri (b q i : Nat) (hi : i ≤ 2) : (q*(b+3)+b+i) / (b+3) = q ∧ (q*(b+3)+b+i) % (b+3) = b+i := by
  rw [Nat.add_assoc]; exact qr _ _ _ (by omega)

theorem wind_eq (s b : Nat) (st : Fin 3 → Fin 3 → Int)
    (hst : ∀ A F : Fin 3, F ≠ A → st A F + st F A = 0)
    (f : Nat → Nat → Fin 3) (hP : Prp s b f) (hO : Off s b f) (i j : Fin s) :
    wsum st f (i.val*(b+3)+b) (j.val*(b+3)+b) = wsum st (aC s b) (i.val*(b+3)+b) (j.val*(b+3)+b) := by
  have hi := i.isLt
  have hj := j.isLt
  have bi : i.val*(b+3)+b+3 ≤ s*(b+3)+b := by
    have := Nat.mul_le_mul_right (b+3) (show i.val+1 ≤ s by omega)
    rw [Nat.add_mul] at this; omega
  have bj : j.val*(b+3)+b+3 ≤ s*(b+3)+b := by
    have := Nat.mul_le_mul_right (b+3) (show j.val+1 ≤ s by omega)
    rw [Nat.add_mul] at this; omega
  have x0 := qri b i.val 0 (by omega)
  have x1 := qri b i.val 1 (by omega)
  have x2 := qri b i.val 2 (by omega)
  have x3 := qr3 b i.val
  have y0 := qri b j.val 0 (by omega)
  have y1 := qri b j.val 1 (by omega)
  have y2 := qri b j.val 2 (by omega)
  have y3 := qr3 b j.val
  rw [Nat.add_zero] at x0 y0
  exact wind_gen s b st hst f hP hO _ _ i.val j.val x0.1 x0.2 x1.1 x1.2 x2.1 x2.2 x3.1 x3.2
    y0.1 y0.2 y1.1 y1.2 y2.1 y2.2 y3.1 y3.2 bi bj

theorem nb_iff (s b x : Nat) (h : x % (b+3) ≤ b) :
    ¬ (x ≤ b ∨ s*(b+3) ≤ x) ↔ (1 ≤ x / (b+3) ∧ x / (b+3) < s) := by
  rw [lo_iff b x h, hi_iff s b x h]
  constructor
  · intro h1
    exact ⟨Nat.pos_of_ne_zero (fun h2 => h1 (Or.inl h2)), Nat.lt_of_not_le (fun h2 => h1 (Or.inr h2))⟩
  · rintro ⟨h1, h2⟩ (h3 | h3) <;> omega

theorem a_prp (s b : Nat) : Prp s b (aC s b) := fun x y h => a_proper s b x y h

theorem full_off_J (s b : Nat) : Off s b (fullC s b) := fun x y _ h => full_off s b x y h

theorem full_ideal (s b : Nat) : Ideal s b (fullC s b) :=
  ⟨fun _ _ _ => Or.inr rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

theorem full_prp (s b : Nat) : Prp s b (fullC s b) :=
  ideal_proper s b _ (full_off_J s b) (full_ideal s b)

theorem structure_main (s b : Nat) (hs : 2 ≤ s) (hb : 0 < b) :
  (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let p := b+3
  let D := s*p+b
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
    (fun v => band v.1 ∨ band v.2)
  let affine := fun (x y : Nat) => (x+y) % 3
  let proper := fun (f : C) => ∀ v ∈ V,
    ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let wind := fun (f : C) (a : F) =>
    let x := a.1.val*p+b
    let y := a.2.val*p+b
    (∑ i ∈ Finset.range 3, (dx f (x+i) y + dy f (x+3) (y+i) -
      dx f (x+i) (y+3) - dy f x (y+i))) / 6
  let agree := fun (U : Finset (Nat × Nat)) (f g : C) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
  let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
  let a := aC s b
  let full := fullC s b

  let low := fun (v w : Nat × Nat) => w.1 / p = v.1 / p ∧ w.2 / p = v.2 / p ∧
    ((v.1 / p + v.2 / p) % 2 = 0 → w.1 ≤ v.1 ∧ w.2 ≤ v.2) ∧
    ((v.1 / p + v.2 / p) % 2 = 1 → v.1 ≤ w.1 ∧ v.2 ≤ w.2)
  proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
     fits a ∧ fits full ∧ (∀ v ∈ J, a v.1 v.2 ≠ full v.1 v.2) ∧
     (∀ f : C, fits f → wind f = wind a) ∧
     (∀ f : C, fits f → ∀ v ∈ J, f v.1 v.2 = a v.1 v.2 ∨ f v.1 v.2 = full v.1 v.2) ∧
     (∀ f : C, fits f → ∀ v ∈ J, ∀ w ∈ J, low v w →
        f v.1 v.2 = full v.1 v.2 → f w.1 w.2 = full w.1 w.2) ∧
     (∀ I : Finset (Nat × Nat), I ⊆ J →
        (∀ v ∈ I, ∀ w ∈ J, low v w → w ∈ I) →
        ∃ f : C, fits f ∧ ∀ v ∈ J, (f v.1 v.2 = full v.1 v.2 ↔ v ∈ I)) ∧
     (∀ v : Nat × Nat, v ∈ V ↔ inV s b v.1 v.2) ∧ (∀ v : Nat × Nat, v ∈ J ↔ inJ s b v.1 v.2) ∧
     (∀ f : C, fits f ↔ (Prp s b f ∧ Off s b f)))) := by
  intro p D F C band border V affine proper step dx dy wind agree J a full low
  have hV : ∀ v : Nat × Nat, v ∈ V ↔ inV s b v.1 v.2 := by
    intro v
    simp only [V, band, D, p, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    unfold inV
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
  have hJ : ∀ v : Nat × Nat, v ∈ J ↔ inJ s b v.1 v.2 := by
    intro v
    simp only [J, Finset.mem_filter]
    rw [hV v]
    simp only [band, border, p]
    constructor
    · rintro ⟨_, h3, h4, h5, h6⟩
      have a1 := (nb_iff s b v.1 h3).1 h5
      have a2 := (nb_iff s b v.2 h4).1 h6
      exact ⟨h3, h4, a1.1, a1.2, a2.1, a2.2⟩
    · intro h
      unfold inJ at h
      have c1 := (Nat.div_lt_iff_lt_mul (show 0 < b+3 by omega)).1 h.2.2.2.1
      have c2 := (Nat.div_lt_iff_lt_mul (show 0 < b+3 by omega)).1 h.2.2.2.2.2
      refine ⟨⟨by omega, by omega, Or.inl h.1⟩, h.1, h.2.1,
        (nb_iff s b v.1 h.1).2 ⟨h.2.2.1, h.2.2.2.1⟩, (nb_iff s b v.2 h.2.1).2 ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
  have hprop : ∀ f : C, proper f ↔ Prp s b f := by
    intro f
    constructor
    · intro h x y hxy
      have := h (x, y) ((hV (x, y)).2 hxy)
      exact ⟨fun h1 => this.1 ((hV (x+1, y)).2 h1), fun h2 => this.2 ((hV (x, y+1)).2 h2)⟩
    · intro h v hv
      have := h v.1 v.2 ((hV v).1 hv)
      exact ⟨fun h1 => this.1 ((hV (v.1+1, v.2)).1 h1), fun h2 => this.2 ((hV (v.1, v.2+1)).1 h2)⟩
  have hst : ∀ A G : Fin 3, G ≠ A → step A G + step G A = 0 := by
    intro A G h
    have hv : G.val ≠ A.val := fun e => h (Fin.ext e)
    have := A.isLt
    have := G.isLt
    simp only [step]
    split_ifs <;> omega
  refine ⟨(hprop a).2 (a_prp s b), ?_, ?_⟩
  · intro v hv hb'
    exact a_affine s b v.1 v.2 ((hV v).1 hv) hb'
  · intro fits
    have toOff : ∀ f : C, fits f → Off s b f := by
      intro f hf x y hv hj
      let _i : ∀ P : Prop, Decidable P := Classical.propDecidable
      exact hf.2 (x, y) (Finset.mem_sdiff.2 ⟨(hV (x, y)).2 hv, fun h' => hj ((hJ (x, y)).1 h')⟩)
    have ofOff : ∀ f : C, Prp s b f → Off s b f → fits f := by
      intro f hP hO
      refine ⟨(hprop f).2 hP, ?_⟩
      intro v hv
      let _i : ∀ P : Prop, Decidable P := Classical.propDecidable
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
      exact hO v.1 v.2 ((hV v).1 h1) (fun h' => h2 ((hJ v).2 h'))
    refine ⟨ofOff a (a_prp s b) (fun _ _ _ _ => rfl), ofOff full (full_prp s b) (full_off_J s b),
      ?_, ?_, ?_, ?_, ?_, hV, hJ,
      fun f => ⟨fun hf => ⟨(hprop f).1 hf.1, toOff f hf⟩, fun h => ofOff f h.1 h.2⟩⟩
    · intro v hv
      exact a_ne_full s b v.1 v.2 ((hJ v).1 hv)
    · intro f hf
      funext a'
      show wsum step f (a'.1.val*(b+3)+b) (a'.2.val*(b+3)+b) / 6 =
        wsum step (aC s b) (a'.1.val*(b+3)+b) (a'.2.val*(b+3)+b) / 6
      rw [wind_eq s b step hst f ((hprop f).1 hf.1) (toOff f hf) a'.1 a'.2]
    · intro f hf v hv
      exact (fits_char s b f ((hprop f).1 hf.1) (toOff f hf)).1 v.1 v.2 ((hJ v).1 hv)
    · intro f hf v hv w hw hl h3
      obtain ⟨l1, l2, l3, l4⟩ := hl
      exact (fits_char s b f ((hprop f).1 hf.1) (toOff f hf)).2 v.1 v.2 w.1 w.2
        ((hJ v).1 hv) ((hJ w).1 hw) l1 l2 l3 l4 h3
    · intro I hI hdown
      let g : Nat → Nat → Fin 3 := fun x y => if (x, y) ∈ I then fullC s b x y else aC s b x y
      have gO : Off s b g := by
        intro x y hv hj
        have : (x, y) ∉ I := fun h => hj ((hJ (x, y)).1 (hI h))
        simp only [g, this, if_false]
      have gI : Ideal s b g := by
        constructor
        · intro x y _
          by_cases h : (x, y) ∈ I
          · right; simp only [g, h, if_true]
          · left; simp only [g, h, if_false]
        · intro x y x' y' hj hj' hx hy hA hB hg
          have hmem : (x, y) ∈ I := by
            by_contra h
            simp only [g, h, if_false] at hg
            exact a_ne_full s b x y hj hg
          have hmem' : (x', y') ∈ I :=
            hdown (x, y) hmem (x', y') ((hJ (x', y')).2 hj') ⟨hx, hy, hA, hB⟩
          simp only [g, hmem', if_true]
      refine ⟨g, ofOff g (ideal_proper s b g gO gI) gO, ?_⟩
      intro v hv
      by_cases h : v ∈ I
      · rw [show g v.1 v.2 = fullC s b v.1 v.2 from by simp only [g, Prod.mk.eta, h, if_true]]
        exact ⟨fun _ => h, fun _ => rfl⟩
      · rw [show g v.1 v.2 = aC s b v.1 v.2 from by simp only [g, Prod.mk.eta, h, if_false]]
        exact ⟨fun e => absurd e (a_ne_full s b v.1 v.2 ((hJ v).1 hv)), fun e => absurd e h⟩

def lx (b x y : Nat) : Nat := if (x / (b+3) + y / (b+3)) % 2 = 0 then x % (b+3) else b - x % (b+3)
def ly (b x y : Nat) : Nat := if (x / (b+3) + y / (b+3)) % 2 = 0 then y % (b+3) else b - y % (b+3)

theorem low_iff (s b x y x' y' : Nat) (h : inJ s b x y) (h' : inJ s b x' y') :
    (x' / (b+3) = x / (b+3) ∧ y' / (b+3) = y / (b+3) ∧
      ((x / (b+3) + y / (b+3)) % 2 = 0 → x' ≤ x ∧ y' ≤ y) ∧
      ((x / (b+3) + y / (b+3)) % 2 = 1 → x ≤ x' ∧ y ≤ y')) ↔
    (x' / (b+3) = x / (b+3) ∧ y' / (b+3) = y / (b+3) ∧ lx b x' y' ≤ lx b x y ∧ ly b x' y' ≤ ly b x y) := by
  unfold inJ at h h'
  have dx := Nat.div_add_mod x (b+3)
  have dy := Nat.div_add_mod y (b+3)
  have dx' := Nat.div_add_mod x' (b+3)
  have dy' := Nat.div_add_mod y' (b+3)
  unfold lx ly
  constructor
  · rintro ⟨e1, e2, h0, h1⟩
    refine ⟨e1, e2, ?_⟩
    rw [e1] at dx'
    rw [e2] at dy'
    rw [e1, e2]
    rcases Nat.mod_two_eq_zero_or_one (x / (b+3) + y / (b+3)) with hp | hp
    · have := h0 hp; split_ifs <;> omega
    · have := h1 hp; split_ifs <;> omega
  · rintro ⟨e1, e2, h0⟩
    rw [e1] at dx'
    rw [e2] at dy'
    rw [e1, e2] at h0
    refine ⟨e1, e2, ?_, ?_⟩
    · intro hp; split_ifs at h0 <;> omega
    · intro hp; split_ifs at h0 <;> omega

theorem lx_le (b x y : Nat) (h : x % (b+3) ≤ b) : lx b x y ≤ b := by
  unfold lx; split_ifs <;> omega

theorem ly_le (b x y : Nat) (h : y % (b+3) ≤ b) : ly b x y ≤ b := by
  unfold ly; split_ifs <;> omega

def jk (s b x y : Nat) : Nat := (x / (b+3) - 1) * (s-1) + (y / (b+3) - 1)

def lc (s b : Nat) (v : Nat × Nat) : Nat × Nat × Nat := (jk s b v.1 v.2, lx b v.1 v.2, ly b v.1 v.2)

noncomputable def Gam (s b : Nat) (D : Nat × Nat × Nat → Prop) (x y : Nat) : Fin 3 :=
  @ite _ (inJ s b x y ∧ D (lc s b (x, y))) (Classical.propDecidable _) (fullC s b x y) (aC s b x y)

def Dn (D : Nat × Nat × Nat → Prop) : Prop :=
  ∀ k x y x' y', D (k, x, y) → x' ≤ x → y' ≤ y → D (k, x', y')

def ex (s b : Nat) (k i : Nat) : Nat :=
  (k / (s-1) + 1) * (b+3) + (if (k / (s-1) + k % (s-1)) % 2 = 0 then i else b - i)
def ey (s b : Nat) (k j : Nat) : Nat :=
  (k % (s-1) + 1) * (b+3) + (if (k / (s-1) + k % (s-1)) % 2 = 0 then j else b - j)

def emb (s b : Nat) (z : Nat × Nat × Nat) : Nat × Nat := (ex s b z.1 z.2.1, ey s b z.1 z.2.2)

theorem Gam_dep (s b : Nat) (D D' : Nat × Nat × Nat → Prop) (x y : Nat)
    (h : D (lc s b (x, y)) ↔ D' (lc s b (x, y))) : Gam s b D x y = Gam s b D' x y := by
  unfold Gam
  by_cases h1 : inJ s b x y ∧ D (lc s b (x, y))
  · rw [if_pos h1, if_pos ⟨h1.1, h.1 h1.2⟩]
  · have h2 : ¬ (inJ s b x y ∧ D' (lc s b (x, y))) := fun h2 => h1 ⟨h2.1, h.2 h2.2⟩
    rw [if_neg h1, if_neg h2]

theorem Gam_off (s b : Nat) (D : Nat × Nat × Nat → Prop) : Off s b (Gam s b D) := by
  intro x y _ hj
  unfold Gam
  rw [if_neg (fun h => hj h.1)]

theorem Gam_ideal (s b : Nat) (D : Nat × Nat × Nat → Prop) (hD : Dn D) : Ideal s b (Gam s b D) := by
  constructor
  · intro x y _
    unfold Gam
    by_cases h : inJ s b x y ∧ D (lc s b (x, y))
    · right; rw [if_pos h]
    · left; rw [if_neg h]
  · intro x y x' y' hj hj' e1 e2 hA hB hg
    have hin : D (lc s b (x, y)) := by
      by_contra hc
      unfold Gam at hg
      rw [if_neg (fun h => hc h.2)] at hg
      exact a_ne_full s b x y hj hg
    have hl := (low_iff s b x y x' y' hj hj').1 ⟨e1, e2, hA, hB⟩
    have hjk : jk s b x' y' = jk s b x y := by unfold jk; rw [e1, e2]
    have hin' : D (lc s b (x', y')) := by
      unfold lc at hin ⊢
      rw [hjk]
      exact hD _ _ _ _ _ hin hl.2.2.1 hl.2.2.2
    unfold Gam
    rw [if_pos ⟨hj', hin'⟩]

theorem Gam_prp (s b : Nat) (D : Nat × Nat × Nat → Prop) (hD : Dn D) : Prp s b (Gam s b D) :=
  ideal_proper s b _ (Gam_off s b D) (Gam_ideal s b D hD)

theorem emb_spec (s b : Nat) (hs : 2 ≤ s) (k i j : Nat) (hk : k < (s-1)^2) (hi : i ≤ b) (hj : j ≤ b) :
    inJ s b (ex s b k i) (ey s b k j) ∧ lc s b (ex s b k i, ey s b k j) = (k, i, j) := by
  have hs1 : 0 < s-1 := by omega
  have hq : k / (s-1) < s-1 := by
    rw [Nat.div_lt_iff_lt_mul hs1]; rw [pow_two] at hk; exact hk
  have hr : k % (s-1) < s-1 := Nat.mod_lt _ hs1
  have hdm := Nat.div_add_mod k (s-1)
  have hX : ex s b k i / (b+3) = k / (s-1) + 1 ∧
      ex s b k i % (b+3) = (if (k / (s-1) + k % (s-1)) % 2 = 0 then i else b - i) := by
    unfold ex; exact qr (b+3) _ _ (by split_ifs <;> omega)
  have hY : ey s b k j / (b+3) = k % (s-1) + 1 ∧
      ey s b k j % (b+3) = (if (k / (s-1) + k % (s-1)) % 2 = 0 then j else b - j) := by
    unfold ey; exact qr (b+3) _ _ (by split_ifs <;> omega)
  have u1 : (if (k / (s-1) + k % (s-1)) % 2 = 0 then i else b - i) ≤ b := by split_ifs <;> omega
  have u2 : (if (k / (s-1) + k % (s-1)) % 2 = 0 then j else b - j) ≤ b := by split_ifs <;> omega
  refine ⟨?_, ?_⟩
  · unfold inJ
    rw [hX.1, hX.2, hY.1, hY.2]
    exact ⟨u1, u2, Nat.le_add_left 1 _, by omega, Nat.le_add_left 1 _, by omega⟩
  · unfold lc jk lx ly
    rw [hX.1, hX.2, hY.1, hY.2]
    simp only [Nat.add_sub_cancel, Prod.mk.injEq]
    refine ⟨by rw [Nat.mul_comm]; exact hdm, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega

theorem sep (s b : Nat) (hs : 2 ≤ s) (D D' : Nat × Nat × Nat → Prop) (k i j : Nat) (hk : k < (s-1)^2)
    (hi : i ≤ b) (hj : j ≤ b) (h1 : D (k, i, j)) (h2 : ¬ D' (k, i, j)) :
    Gam s b D (ex s b k i) (ey s b k j) ≠ Gam s b D' (ex s b k i) (ey s b k j) := by
  obtain ⟨hJ, hl⟩ := emb_spec s b hs k i j hk hi hj
  unfold Gam
  rw [hl, if_pos ⟨hJ, h1⟩, if_neg (fun h => h2 h.2)]
  exact fun h => a_ne_full s b _ _ hJ h.symm

theorem emb_lc (s b x y : Nat) (hs : 2 ≤ s) (h : inJ s b x y) :
    jk s b x y < (s-1)^2 ∧ lx b x y ≤ b ∧ ly b x y ≤ b ∧
    ex s b (jk s b x y) (lx b x y) = x ∧ ey s b (jk s b x y) (ly b x y) = y := by
  unfold inJ at h
  have hs1 : 0 < s-1 := by omega
  have e1 : jk s b x y / (s-1) = x / (b+3) - 1 ∧ jk s b x y % (s-1) = y / (b+3) - 1 := by
    have := qr (s-1) (x / (b+3) - 1) (y / (b+3) - 1) (by omega)
    unfold jk; exact this
  have dx := Nat.div_add_mod x (b+3)
  have dy := Nat.div_add_mod y (b+3)
  have hk : jk s b x y < (s-1)^2 := by
    rw [pow_two]
    have := Nat.mul_le_mul_right (s-1) (show x / (b+3) - 1 + 1 ≤ s-1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    unfold jk; omega
  refine ⟨hk, lx_le b x y h.1, ly_le b x y h.2.1, ?_, ?_⟩
  · unfold ex lx
    rw [e1.1, e1.2, show x / (b+3) - 1 + 1 = x / (b+3) by omega]
    have hc : ((x / (b+3) - 1 + (y / (b+3) - 1)) % 2 = 0) ↔ ((x / (b+3) + y / (b+3)) % 2 = 0) := by
      constructor <;> intro h' <;> omega
    rw [Nat.mul_comm] at dx
    by_cases hp : (x / (b+3) + y / (b+3)) % 2 = 0
    · rw [if_pos (hc.2 hp), if_pos hp]; omega
    · rw [if_neg (fun h' => hp (hc.1 h')), if_neg hp]; omega
  · unfold ey ly
    rw [e1.1, e1.2, show y / (b+3) - 1 + 1 = y / (b+3) by omega]
    have hc : ((x / (b+3) - 1 + (y / (b+3) - 1)) % 2 = 0) ↔ ((x / (b+3) + y / (b+3)) % 2 = 0) := by
      constructor <;> intro h' <;> omega
    rw [Nat.mul_comm] at dy
    by_cases hp : (x / (b+3) + y / (b+3)) % 2 = 0
    · rw [if_pos (hc.2 hp), if_pos hp]; omega
    · rw [if_neg (fun h' => hp (hc.1 h')), if_neg hp]; omega

theorem ex_div (s b k i : Nat) (hi : i ≤ b) : ex s b k i / (b+3) = k / (s-1) + 1 := by
  unfold ex; exact (qr (b+3) _ _ (by split_ifs <;> omega)).1

theorem ey_div (s b k j : Nat) (hj : j ≤ b) : ey s b k j / (b+3) = k % (s-1) + 1 := by
  unfold ey; exact (qr (b+3) _ _ (by split_ifs <;> omega)).1

theorem Gam_complete (s b : Nat) (hs : 2 ≤ s) (f : Nat → Nat → Fin 3) (hP : Prp s b f) (hO : Off s b f) :
    ∃ D : Nat × Nat × Nat → Prop, Dn D ∧
      (∀ z, D z → z.1 < (s-1)^2 ∧ z.2.1 ≤ b ∧ z.2.2 ≤ b) ∧
      ∀ x y, inV s b x y → f x y = Gam s b D x y := by
  have hI := fits_char s b f hP hO
  obtain ⟨D, hD⟩ : ∃ D : Nat × Nat × Nat → Prop, ∀ z, D z ↔ (z.1 < (s-1)^2 ∧ z.2.1 ≤ b ∧ z.2.2 ≤ b ∧
      f (ex s b z.1 z.2.1) (ey s b z.1 z.2.2) = fullC s b (ex s b z.1 z.2.1) (ey s b z.1 z.2.2)) :=
    ⟨_, fun _ => Iff.rfl⟩
  refine ⟨D, ?_, ?_, ?_⟩
  · intro k x y x' y' hz hx hy
    have hz' : k < (s-1)^2 ∧ x ≤ b ∧ y ≤ b ∧
        f (ex s b k x) (ey s b k y) = fullC s b (ex s b k x) (ey s b k y) := (hD _).1 hz
    obtain ⟨h1, h2, h3, h4⟩ := hz'
    apply (hD _).2
    show k < (s-1)^2 ∧ x' ≤ b ∧ y' ≤ b ∧
        f (ex s b k x') (ey s b k y') = fullC s b (ex s b k x') (ey s b k y')
    refine ⟨h1, by omega, by omega, ?_⟩
    obtain ⟨j1, l1⟩ := emb_spec s b hs k x y h1 h2 h3
    obtain ⟨j2, l2⟩ := emb_spec s b hs k x' y' h1 (by omega) (by omega)
    have q1 : lx b (ex s b k x') (ey s b k y') ≤ lx b (ex s b k x) (ey s b k y) := by
      have a1 := congrArg (fun t => t.2.1) l1
      have a2 := congrArg (fun t => t.2.1) l2
      simp only [lc] at a1 a2
      rw [a1, a2]; exact hx
    have q2 : ly b (ex s b k x') (ey s b k y') ≤ ly b (ex s b k x) (ey s b k y) := by
      have a1 := congrArg (fun t => t.2.2) l1
      have a2 := congrArg (fun t => t.2.2) l2
      simp only [lc] at a1 a2
      rw [a1, a2]; exact hy
    have lw := (low_iff s b _ _ _ _ j1 j2).2
      ⟨by rw [ex_div s b k x' (by omega), ex_div s b k x h2],
       by rw [ey_div s b k y' (by omega), ey_div s b k y h3], q1, q2⟩
    exact hI.2 _ _ _ _ j1 j2 lw.1 lw.2.1 lw.2.2.1 lw.2.2.2 h4
  · intro z hz
    have := (hD z).1 hz
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · intro x y hv
    by_cases hj : inJ s b x y
    · obtain ⟨k1, k2, k3, k4, k5⟩ := emb_lc s b x y hs hj
      have hc : D (lc s b (x, y)) ↔ f x y = fullC s b x y := by
        rw [hD]
        show (jk s b x y < (s-1)^2 ∧ lx b x y ≤ b ∧ ly b x y ≤ b ∧
          f (ex s b (jk s b x y) (lx b x y)) (ey s b (jk s b x y) (ly b x y)) =
            fullC s b (ex s b (jk s b x y) (lx b x y)) (ey s b (jk s b x y) (ly b x y))) ↔ _
        rw [k4, k5]
        exact ⟨fun h => h.2.2.2, fun h => ⟨k1, k2, k3, h⟩⟩
      unfold Gam
      rcases hI.1 x y hj with e | e
      · rw [if_neg (fun h => a_ne_full s b x y hj (e.symm.trans (hc.1 h.2)))]; exact e
      · rw [if_pos ⟨hj, hc.2 e⟩]; exact e
    · rw [hO x y hv hj, Gam_off s b _ x y hv hj]

def CountGoal (s b : Nat) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let p := b+3
  let D := s*p+b
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
    (fun v => band v.1 ∨ band v.2)
  let proper := fun (f : C) => ∀ v ∈ V,
    ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
  let agree := fun (U : Finset (Nat × Nat)) (f g : C) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
  let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
  let n := b+1
  let m := (s-1)^2
  let a : C := aC s b
  let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
  let X := Nat × Nat
  let Y := List (Option (Fin 3))
  let hist := fun (y : Nat → Y) (i : Nat) => List.ofFn (fun j : Fin i => y j.val)
  ∀ R e : Nat, 2 ≤ R →
    let legal := fun (P : List Y → List X) (y : Nat → Y) (c : C) =>
      (∀ i : Fin R,
        let bank := P (hist y i.val)
        let word := bank.map (fun v => c v.1 v.2)
        let z := y i.val
        z.length = bank.length ∧
          ∀ pair ∈ z.zip word, pair.1 = some pair.2 ∨ (i.val+1 < R ∧ pair.1 = none)) ∧
      (∑ i : Fin R, ((y i.val).filter (fun x => decide (x = none))).length) ≤ e
    let works := fun (q : Nat) => ∃ P : List Y → List X,
      (∀ past, ∀ v ∈ P past, v ∈ J) ∧
      (∀ (c : C) (y : Nat → Y), fits c → legal P y c →
        (∑ i : Fin R, (P (hist y i.val)).length) ≤ q) ∧
      ∀ (c l : C) (y : Nat → Y), fits c → fits l → legal P y c → legal P y l → agree V c l
    let test := fun (q : Nat) => ∀ j : Nat, j < R →
      let d : Nat := 2^(R-j)
      m^(d-1) * n^d * (min e (m*n^2))^j ≤ q^(d+j-1)
    ∀ q : Nat, (test q → works (16*R*q)) ∧ (works q → test ((128*(R+1))^R*q))

theorem final_of (hc : ∀ s b : Nat, 2 ≤ s → 0 < b → CountGoal s b) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b : Nat, 2 ≤ s → 0 < b →
  let p := b+3
  let D := s*p+b
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
    (fun v => band v.1 ∨ band v.2)
  let affine := fun (x y : Nat) => (x+y) % 3
  let proper := fun (f : C) => ∀ v ∈ V,
    ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let wind := fun (f : C) (a : F) =>
    let x := a.1.val*p+b
    let y := a.2.val*p+b
    (∑ i ∈ Finset.range 3, (dx f (x+i) y + dy f (x+3) (y+i) -
      dx f (x+i) (y+3) - dy f x (y+i))) / 6
  let agree := fun (U : Finset (Nat × Nat)) (f g : C) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
  let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
  let n := b+1
  let m := (s-1)^2
  ∃ a : C, proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
     let X := Nat × Nat
     let Y := List (Option (Fin 3))
     let hist := fun (y : Nat → Y) (i : Nat) => List.ofFn (fun j : Fin i => y j.val)
     (∀ c : C, fits c → wind c = wind a) ∧
     ∀ R e : Nat, 2 ≤ R →
       let legal := fun (P : List Y → List X) (y : Nat → Y) (c : C) =>
         (∀ i : Fin R,
           let bank := P (hist y i.val)
           let word := bank.map (fun v => c v.1 v.2)
           let z := y i.val
           z.length = bank.length ∧
             ∀ pair ∈ z.zip word, pair.1 = some pair.2 ∨ (i.val+1 < R ∧ pair.1 = none)) ∧
         (∑ i : Fin R, ((y i.val).filter (fun x => decide (x = none))).length) ≤ e
       let works := fun (q : Nat) => ∃ P : List Y → List X,
         (∀ past, ∀ v ∈ P past, v ∈ J) ∧
         (∀ (c : C) (y : Nat → Y), fits c → legal P y c →
           (∑ i : Fin R, (P (hist y i.val)).length) ≤ q) ∧
         ∀ (c l : C) (y : Nat → Y), fits c → fits l → legal P y c → legal P y l → agree V c l
       let test := fun (q : Nat) => ∀ j : Nat, j < R →
         let d : Nat := 2^(R-j)
         m^(d-1) * n^d * (min e (m*n^2))^j ≤ q^(d+j-1)
       ∀ q : Nat, (test q → works (16*R*q)) ∧ (works q → test ((128*(R+1))^R*q)))) := by
  intro s b hs hb
  obtain ⟨hA, hAff, hrest⟩ := structure_main s b hs hb
  obtain ⟨_, _, _, hwind, _⟩ := hrest
  intro p D F C band border V affine proper step dx dy wind agree J n m
  refine ⟨aC s b, hA, hAff, ?_⟩
  intro fits X Y hist
  exact ⟨hwind, hc s b hs hb⟩

theorem card_J (s b : Nat) (hs : 2 ≤ s) (J : Finset (Nat × Nat)) (hJ : ∀ v, v ∈ J ↔ inJ s b v.1 v.2) :
    J.card = (s-1)^2 * (b+1)^2 := by
  have hJe : J = ((Finset.range ((s-1)^2)) ×ˢ ((Finset.range (b+1)) ×ˢ (Finset.range (b+1)))).image
      (emb s b) := by
    ext v
    rw [hJ, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨k1, k2, k3, k4, k5⟩ := emb_lc s b v.1 v.2 hs h
      refine ⟨lc s b v, ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range, lc]; omega
      · show (ex s b (jk s b v.1 v.2) (lx b v.1 v.2), ey s b (jk s b v.1 v.2) (ly b v.1 v.2)) = v
        rw [k4, k5]
    · rintro ⟨⟨z1, z2, z3⟩, hz, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range] at hz
      exact (emb_spec s b hs z1 z2 z3 hz.1 (by omega) (by omega)).1
  have hinj : Set.InjOn (emb s b)
      (↑((Finset.range ((s-1)^2)) ×ˢ ((Finset.range (b+1)) ×ˢ (Finset.range (b+1))) :
        Finset (Nat × Nat × Nat))) := by
    rintro ⟨z1, z2, z3⟩ hz ⟨w1, w2, w3⟩ hw he
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hz hw
    have e1 := (emb_spec s b hs z1 z2 z3 hz.1 (by omega) (by omega)).2
    have e2 := (emb_spec s b hs w1 w2 w3 hw.1 (by omega) (by omega)).2
    have e3 : lc s b (emb s b (z1, z2, z3)) = lc s b (emb s b (w1, w2, w3)) := congrArg (lc s b) he
    rw [← e1, ← e2]
    exact e3
  rw [hJe, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product, Finset.card_range,
    Finset.card_range]
  ring

theorem Gam_emb (s b : Nat) (hs : 2 ≤ s) (D : Nat × Nat × Nat → Prop) (k i j : Nat) (hk : k < (s-1)^2)
    (hi : i ≤ b) (hj : j ≤ b) :
    Gam s b D (ex s b k i) (ey s b k j) = fullC s b (ex s b k i) (ey s b k j) ↔ D (k, i, j) := by
  obtain ⟨hJ, hl⟩ := emb_spec s b hs k i j hk hi hj
  unfold Gam
  rw [hl]
  by_cases h : D (k, i, j)
  · rw [if_pos ⟨hJ, h⟩]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg (fun h' => h h'.2)]
    exact ⟨fun e => absurd e (a_ne_full s b _ _ hJ), fun e => absurd e h⟩

theorem agree_of_J (s b : Nat) (c l : Nat → Nat → Fin 3) (hc : Off s b c) (hl : Off s b l)
    (h : ∀ x y, inJ s b x y → c x y = l x y) : ∀ x y, inV s b x y → c x y = l x y := by
  intro x y hv
  by_cases hj : inJ s b x y
  · exact h x y hj
  · rw [hc x y hv hj, hl x y hv hj]

theorem Gam_ext (s b : Nat) (hs : 2 ≤ s) (D D' : Nat × Nat × Nat → Prop)
    (h : ∀ k i j, k < (s-1)^2 → i ≤ b → j ≤ b → (D (k, i, j) ↔ D' (k, i, j))) :
    ∀ x y, Gam s b D x y = Gam s b D' x y := by
  intro x y
  by_cases hj : inJ s b x y
  · obtain ⟨k1, k2, k3, _, _⟩ := emb_lc s b x y hs hj
    exact Gam_dep s b D D' x y (h _ _ _ k1 k2 k3)
  · unfold Gam
    rw [if_neg (fun h' => hj h'.1), if_neg (fun h' => hj h'.1)]

theorem Gam_val (s b : Nat) (D : Nat × Nat × Nat → Prop) (x y : Nat) :
    Gam s b D x y = aC s b x y ∨ Gam s b D x y = fullC s b x y := by
  unfold Gam
  by_cases h : inJ s b x y ∧ D (lc s b (x, y))
  · right; rw [if_pos h]
  · left; rw [if_neg h]

theorem lc_dom (s b x y : Nat) (hs : 2 ≤ s) (h : inJ s b x y) :
    (lc s b (x, y)).1 < (s-1)^2 ∧ (lc s b (x, y)).2.1 ≤ b ∧ (lc s b (x, y)).2.2 ≤ b := by
  obtain ⟨k1, k2, k3, _, _⟩ := emb_lc s b x y hs h
  exact ⟨k1, k2, k3⟩

theorem emb_mem (s b : Nat) (hs : 2 ≤ s) (z : Nat × Nat × Nat)
    (hz : z.1 < (s-1)^2 ∧ z.2.1 < b+1 ∧ z.2.2 < b+1) : inJ s b (emb s b z).1 (emb s b z).2 :=
  (emb_spec s b hs z.1 z.2.1 z.2.2 hz.1 (by omega) (by omega)).1

theorem emb_inj (s b : Nat) (hs : 2 ≤ s) (z z' : Nat × Nat × Nat)
    (hz : z.1 < (s-1)^2 ∧ z.2.1 < b+1 ∧ z.2.2 < b+1) (hz' : z'.1 < (s-1)^2 ∧ z'.2.1 < b+1 ∧ z'.2.2 < b+1)
    (he : emb s b z = emb s b z') : z = z' := by
  rcases z with ⟨z1, z2, z3⟩
  rcases z' with ⟨w1, w2, w3⟩
  have a1 : z1 < (s-1)^2 ∧ z2 < b+1 ∧ z3 < b+1 := hz
  have a2 : w1 < (s-1)^2 ∧ w2 < b+1 ∧ w3 < b+1 := hz'
  have e1 := (emb_spec s b hs z1 z2 z3 a1.1 (by omega) (by omega)).2
  have e2 := (emb_spec s b hs w1 w2 w3 a2.1 (by omega) (by omega)).2
  have e3 : lc s b (emb s b (z1, z2, z3)) = lc s b (emb s b (w1, w2, w3)) := congrArg (lc s b) he
  rw [← e1, ← e2]
  exact e3

theorem gamF_eq (s b : Nat) (hs : 2 ≤ s) (D : Nat × Nat × Nat → Prop)
    (hD1 : ∀ z, D z → z.1 < (s-1)^2 ∧ z.2.1 < b+1 ∧ z.2.2 < b+1) (x y : Nat) :
    @ite _ (∃ z, D z ∧ emb s b z = (x, y)) (Classical.propDecidable _) (fullC s b x y) (aC s b x y) =
      Gam s b D x y := by
  unfold Gam
  have key : (∃ z, D z ∧ emb s b z = (x, y)) ↔ (inJ s b x y ∧ D (lc s b (x, y))) := by
    constructor
    · rintro ⟨z, hz, he⟩
      have hd := hD1 z hz
      have hm := emb_mem s b hs z hd
      rw [he] at hm
      refine ⟨hm, ?_⟩
      rcases z with ⟨z1, z2, z3⟩
      have a1 : z1 < (s-1)^2 ∧ z2 < b+1 ∧ z3 < b+1 := hd
      have e1 := (emb_spec s b hs z1 z2 z3 a1.1 (by omega) (by omega)).2
      have e3 : lc s b (emb s b (z1, z2, z3)) = lc s b (x, y) := congrArg (lc s b) he
      have e4 : lc s b (x, y) = (z1, z2, z3) := e3.symm.trans e1
      rw [e4]; exact hz
    · rintro ⟨hj, hd⟩
      obtain ⟨k1, k2, k3, k4, k5⟩ := emb_lc s b x y hs hj
      refine ⟨lc s b (x, y), hd, ?_⟩
      show (ex s b (jk s b x y) (lx b x y), ey s b (jk s b x y) (ly b x y)) = (x, y)
      rw [k4, k5]
  by_cases h : inJ s b x y ∧ D (lc s b (x, y))
  · rw [if_pos (key.2 h), if_pos h]
  · rw [if_neg (fun h' => h (key.1 h')), if_neg h]

theorem gamF_fits (s b : Nat) (hs : 2 ≤ s) (D : Nat × Nat × Nat → Prop)
    (hD1 : ∀ z, D z → z.1 < (s-1)^2 ∧ z.2.1 < b+1 ∧ z.2.2 < b+1)
    (hD2 : ∀ z w, D w → z.1 = w.1 → z.2.1 ≤ w.2.1 → z.2.2 ≤ w.2.2 → D z) :
    Prp s b (fun x y => @ite _ (∃ z, D z ∧ emb s b z = (x, y)) (Classical.propDecidable _)
      (fullC s b x y) (aC s b x y)) ∧
    Off s b (fun x y => @ite _ (∃ z, D z ∧ emb s b z = (x, y)) (Classical.propDecidable _)
      (fullC s b x y) (aC s b x y)) := by
  have hfun : (fun x y => @ite _ (∃ z, D z ∧ emb s b z = (x, y)) (Classical.propDecidable _)
      (fullC s b x y) (aC s b x y)) = Gam s b D := by
    funext x y; exact gamF_eq s b hs D hD1 x y
  have hDn : Dn D := fun k x y x' y' h hx hy => hD2 (k, x', y') (k, x, y) h rfl hx hy
  rw [hfun]
  exact ⟨Gam_prp s b D hDn, Gam_off s b D⟩

theorem J_V (s b x y : Nat) (h : inJ s b x y) : inV s b x y := by
  unfold inJ at h
  have c1 := (Nat.div_lt_iff_lt_mul (show 0 < b+3 by omega)).1 h.2.2.2.1
  have c2 := (Nat.div_lt_iff_lt_mul (show 0 < b+3 by omega)).1 h.2.2.2.2.2
  unfold inV
  exact ⟨by omega, by omega, Or.inl h.1⟩

theorem site_iff (s b : Nat) (hs : 2 ≤ s) (f : Nat → Nat → Fin 3) (D : Nat × Nat × Nat → Prop)
    (hf : ∀ x y, inV s b x y → f x y = Gam s b D x y) (j x y : Nat) (hj : j < (s-1)^2) (hx : x ≤ b)
    (hy : y ≤ b) :
    f (ex s b j x) (ey s b j y) = fullC s b (ex s b j x) (ey s b j y) ↔ D (j, x, y) := by
  have hJ := (emb_spec s b hs j x y hj hx hy).1
  rw [hf _ _ (J_V s b _ _ hJ)]
  exact Gam_emb s b hs D j x y hj hx hy

theorem ub_down (s b : Nat) (hs : 2 ≤ s) (f : Nat → Nat → Fin 3) (hP : Prp s b f) (hO : Off s b f)
    (j x y x' y' : Nat) (hj : j < (s-1)^2) (hx : x ≤ x') (hy : y ≤ y') (hx' : x' ≤ b) (hy' : y' ≤ b)
    (h : f (ex s b j x') (ey s b j y') = fullC s b (ex s b j x') (ey s b j y')) :
    f (ex s b j x) (ey s b j y) = fullC s b (ex s b j x) (ey s b j y) := by
  obtain ⟨D, hD, _, hf⟩ := Gam_complete s b hs f hP hO
  have h1 := (site_iff s b hs f D hf j x' y' hj hx' hy').1 h
  exact (site_iff s b hs f D hf j x y hj (by omega) (by omega)).2 (hD j x' y' x y h1 hx hy)

theorem ub_ident (s b : Nat) (hs : 2 ≤ s) (c l : Nat → Nat → Fin 3) (hcP : Prp s b c) (hcO : Off s b c)
    (hlP : Prp s b l) (hlO : Off s b l)
    (h : ∀ j x y, j < (s-1)^2 → x ≤ b → y ≤ b →
      (c (ex s b j x) (ey s b j y) = fullC s b (ex s b j x) (ey s b j y) ↔
       l (ex s b j x) (ey s b j y) = fullC s b (ex s b j x) (ey s b j y))) :
    ∀ x y, inV s b x y → c x y = l x y := by
  obtain ⟨Dc, _, _, hc⟩ := Gam_complete s b hs c hcP hcO
  obtain ⟨Dl, _, _, hl⟩ := Gam_complete s b hs l hlP hlO
  have hext := Gam_ext s b hs Dc Dl (fun k i j hk hi hj =>
    ((site_iff s b hs c Dc hc k i j hk hi hj).symm.trans (h k i j hk hi hj)).trans
      (site_iff s b hs l Dl hl k i j hk hi hj))
  intro x y hv
  rw [hc x y hv, hl x y hv, hext x y]

abbrev Yl := List (Option (Fin 3))
abbrev Cl := Nat → Nat → Fin 3

def hst (y : Nat → Yl) (i : Nat) : List Yl := List.ofFn (fun j : Fin i => y j.val)

theorem hst_congr (y y' : Nat → Yl) (i : Nat) (h : ∀ j < i, y j = y' j) :
    hst y i = hst y' i := by
  unfold hst; congr 1; funext j; exact h j.val j.isLt

def ROK (R : Nat) (P : List Yl → List (Nat × Nat)) (y : Nat → Yl) (c : Cl) (i : Nat) : Prop :=
  (y i).length = (P (hst y i)).length ∧
  ∀ pair ∈ (y i).zip ((P (hst y i)).map (fun v => c v.1 v.2)),
    pair.1 = some pair.2 ∨ (i+1 < R ∧ pair.1 = none)

noncomputable def nb (z : Yl) : Nat :=
  (z.filter (fun x => @decide (x = none) (Classical.propDecidable _))).length

def Lgl (R e : Nat) (P : List Yl → List (Nat × Nat)) (y : Nat → Yl) (c : Cl) : Prop :=
  (∀ i < R, ROK R P y c i) ∧ (∑ i ∈ Finset.range R, nb (y i)) ≤ e

theorem zip_some (l : List (Nat × Nat)) (f : Nat × Nat → Fin 3) :
    ∀ pair ∈ (l.map (fun v => some (f v))).zip (l.map f), pair.1 = some pair.2 := by
  induction l with
  | nil => simp
  | cons x t ih =>
    intro pair hp
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with h | h
    · rw [h]
    · exact ih pair h

theorem nb_some (l : List (Nat × Nat)) (f : Nat × Nat → Fin 3) :
    nb (l.map (fun v => some (f v))) = 0 := by
  unfold nb
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨v, _, rfl⟩ := ha
  simp

theorem ext_truth (R e : Nat) (P : List Yl → List (Nat × Nat)) (c : Cl) :
    ∀ t k (y : Nat → Yl), k + t = R → (∀ i < k, ROK R P y c i) →
      (∑ i ∈ Finset.range k, nb (y i)) ≤ e →
      ∃ y' : Nat → Yl, (∀ i < k, y' i = y i) ∧ Lgl R e P y' c := by
  intro t
  induction t with
  | zero =>
    intro k y hk h1 h2
    exact ⟨y, fun _ _ => rfl, fun i hi => h1 i (by omega), by rw [← hk]; simpa using h2⟩
  | succ t ih =>
    intro k y hk h1 h2
    let y1 : Nat → Yl := Function.update y k
      ((P (hst y k)).map (fun v => some (c v.1 v.2)))
    have hy1 : ∀ i < k, y1 i = y i := fun i hi => by
      simp only [y1]; rw [Function.update_of_ne (by omega)]
    have hh : ∀ i ≤ k, hst y1 i = hst y i := fun i hi =>
      hst_congr _ _ _ (fun j hj => hy1 j (by omega))
    have hk1 : y1 k = (P (hst y k)).map (fun v => some (c v.1 v.2)) := by
      simp only [y1]; rw [Function.update_self]
    obtain ⟨y', hy', hL⟩ := ih (k+1) y1 (by omega) (by
      intro i hi
      rcases Nat.lt_or_ge i k with h | h
      · have := h1 i h
        unfold ROK at this ⊢
        rw [hy1 i h, hh i (by omega)]; exact this
      · have hik : i = k := by omega
        subst hik
        unfold ROK
        rw [hk1, hh i le_rfl]
        refine ⟨by simp, ?_⟩
        intro pair hp
        left
        exact zip_some (P (hst y i)) (fun v => c v.1 v.2) pair hp) (by
      rw [Finset.sum_range_succ, hk1, nb_some]
      rw [Finset.sum_congr rfl (fun i hi => by rw [hy1 i (Finset.mem_range.mp hi)])]
      simpa using h2)
    exact ⟨y', fun i hi => by rw [hy' i (by omega), hy1 i hi], hL⟩

theorem lgl_transfer (R e : Nat) (P : List Yl → List (Nat × Nat)) (y : Nat → Yl) (c l : Cl)
    (k : Nat) (hc : Lgl R e P y c) (hlow : ∀ i < k, ROK R P y l i)
    (hhigh : ∀ i, k ≤ i → i < R → ∀ v ∈ P (hst y i), l v.1 v.2 = c v.1 v.2) :
    Lgl R e P y l := by
  refine ⟨?_, hc.2⟩
  intro i hi
  rcases Nat.lt_or_ge i k with h | h
  · exact hlow i h
  · have := hc.1 i hi
    unfold ROK at this ⊢
    have hm : (P (hst y i)).map (fun v => l v.1 v.2) = (P (hst y i)).map (fun v => c v.1 v.2) :=
      List.map_congr_left (fun v hv => hhigh i h hi v hv)
    rw [hm]; exact this
theorem c_p128 (t : Nat) : (128:Nat)^t = (2^t)^7 := by
  rw [← pow_mul, show (128:Nat) = 2^7 by norm_num, ← pow_mul, Nat.mul_comm]

theorem c_p4 (t : Nat) : (4:Nat)^t = (2^t)^2 := by
  rw [← pow_mul, show (4:Nat) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm]

theorem c_p128b (t : Nat) : (128:Nat)^(2*t+1) = 128 * (2^t)^14 := by
  rw [pow_succ, Nat.mul_comm 2 t, pow_mul, c_p128]; ring

theorem ar_truth (M L M' L' K q c t : Nat) (hK : 1 ≤ K) (hc : 1 ≤ c)
    (hM : K*M ≤ 2*M') (hL : L ≤ 4*K*L') (hKM : K*K*M ≤ 8*q)
    (ih : M'^t * L'^(t+1) ≤ (c*q)^t) :
    M^(2*t+1) * L^(2*t+2) ≤ (128*c*q)^(2*t+1) := by
  have h1 : (K*M)^t * L^(t+1) ≤ (2*M')^t * (4*K*L')^(t+1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hM t) (Nat.pow_le_pow_left hL _)
  have h2 : K^t * (M^t * L^(t+1)) ≤ K^t * (2^t * 4^(t+1) * K * (c*q)^t) := by
    calc K^t * (M^t * L^(t+1)) = (K*M)^t * L^(t+1) := by ring
      _ ≤ (2*M')^t * (4*K*L')^(t+1) := h1
      _ = (2^t * 4^(t+1) * K) * K^t * (M'^t * L'^(t+1)) := by ring
      _ ≤ (2^t * 4^(t+1) * K) * K^t * (c*q)^t := Nat.mul_le_mul_left _ ih
      _ = K^t * (2^t * 4^(t+1) * K * (c*q)^t) := by ring
  have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
  have h4 : (M^t * L^(t+1))^2 ≤ (2^t * 4^(t+1) * K * (c*q)^t)^2 := Nat.pow_le_pow_left h3 2
  have hX : 1 ≤ 2^t := Nat.one_le_two_pow
  have hct : c^(2*t) ≤ c^(2*t+1) := Nat.pow_le_pow_right hc (by omega)
  calc M^(2*t+1) * L^(2*t+2) = M * (M^t * L^(t+1))^2 := by ring
    _ ≤ M * (2^t * 4^(t+1) * K * (c*q)^t)^2 := Nat.mul_le_mul_left _ h4
    _ = (2^t * 4^(t+1))^2 * (K*K*M) * (c*q)^(2*t) := by ring
    _ ≤ (2^t * 4^(t+1))^2 * (8*q) * (c*q)^(2*t) := by gcongr
    _ = 128 * (2^t)^6 * c^(2*t) * q^(2*t+1) := by rw [pow_succ, c_p4]; ring
    _ ≤ 128 * (2^t)^14 * c^(2*t+1) * q^(2*t+1) := by
        have a1 : (2^t)^6 ≤ (2^t)^14 := Nat.pow_le_pow_right hX (by omega)
        have a2 := Nat.mul_le_mul a1 hct
        calc 128 * (2^t)^6 * c^(2*t) * q^(2*t+1) = 128 * ((2^t)^6 * c^(2*t)) * q^(2*t+1) := by ring
          _ ≤ 128 * ((2^t)^14 * c^(2*t+1)) * q^(2*t+1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a2)
          _ = _ := by ring
    _ = (128*c*q)^(2*t+1) := by rw [mul_pow, mul_pow, c_p128b]; try ring

theorem ar_truth_deg (M L q c t : Nat) (hc : 1 ≤ c) (hMq : M ≤ q) (hML : M*L*L ≤ 32*q) :
    M^(2*t+1) * L^(2*t+2) ≤ (128*c*q)^(2*t+1) := by
  have h1 : M^t ≤ q^t := Nat.pow_le_pow_left hMq t
  have h2 : (M*L*L)^(t+1) ≤ (32*q)^(t+1) := Nat.pow_le_pow_left hML _
  have hX : 1 ≤ 2^t := Nat.one_le_two_pow
  have hc1 : 1 ≤ c^(2*t+1) := Nat.one_le_pow _ _ hc
  calc M^(2*t+1) * L^(2*t+2) = M^t * (M*L*L)^(t+1) := by ring
    _ ≤ q^t * (32*q)^(t+1) := Nat.mul_le_mul h1 h2
    _ = 32 * (2^t)^5 * q^(2*t+1) := by
        rw [show (32:Nat) = 2^5 by norm_num, mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    _ ≤ 128 * (2^t)^14 * c^(2*t+1) * q^(2*t+1) := by
        have a1 : (2^t)^5 ≤ (2^t)^14 := Nat.pow_le_pow_right hX (by omega)
        have a2 : 32 * (2^t)^5 ≤ 128 * (2^t)^14 * c^(2*t+1) := by
          calc 32 * (2^t)^5 ≤ 128 * (2^t)^14 := by omega
            _ = 128 * (2^t)^14 * 1 := by ring
            _ ≤ 128 * (2^t)^14 * c^(2*t+1) := Nat.mul_le_mul_left _ hc1
        exact Nat.mul_le_mul_right _ a2
    _ = (128*c*q)^(2*t+1) := by rw [mul_pow, mul_pow, c_p128b]; try ring

theorem ar_blank (M L M' L' K q e c R t i : Nat) (hc : 1 ≤ c) (hR : 1 ≤ R)
    (hM : K*M ≤ M') (hL : L ≤ 4*K*L') (hKe : K*e ≤ R*q)
    (ih : M'^t * L'^(t+1) * e^i ≤ (c*q)^(t+i)) :
    M^t * L^(t+1) * e^(i+1) ≤ (16*R*c*q)^(t+(i+1)) := by
  have h1 : M^t * L^(t+1) ≤ M^t * (4*K*L')^(t+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)
  have hX : 1 ≤ 4^(t+1) := Nat.one_le_pow _ _ (by norm_num)
  calc M^t * L^(t+1) * e^(i+1) ≤ M^t * (4*K*L')^(t+1) * e^(i+1) := Nat.mul_le_mul_right _ h1
    _ = 4^(t+1) * (K*e) * ((K*M)^t * L'^(t+1) * e^i) := by ring
    _ ≤ 4^(t+1) * (R*q) * (M'^t * L'^(t+1) * e^i) := by
        gcongr
    _ ≤ 4^(t+1) * (R*q) * (c*q)^(t+i) := Nat.mul_le_mul_left _ ih
    _ = 4^(t+1) * R * c^(t+i) * q^(t+(i+1)) := by ring
    _ ≤ 16^(t+(i+1)) * R^(t+(i+1)) * c^(t+(i+1)) * q^(t+(i+1)) := by
        have a1 : 4^(t+1) ≤ 16^(t+(i+1)) := le_trans (Nat.pow_le_pow_left (by norm_num : 4 ≤ 16) _)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        have a2 : R ≤ R^(t+(i+1)) := by
          calc R = R^1 := (pow_one R).symm
            _ ≤ _ := Nat.pow_le_pow_right hR (by omega)
        have a3 : c^(t+i) ≤ c^(t+(i+1)) := Nat.pow_le_pow_right hc (by omega)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3)
    _ = (16*R*c*q)^(t+(i+1)) := by ring

theorem ar_blank_deg (M L q e c R t i : Nat) (hc : 1 ≤ c) (hR : 1 ≤ R)
    (hML : M*L ≤ c*q) (hLe : L*e ≤ 2*R*q) (heq : e ≤ q) :
    M^t * L^(t+1) * e^(i+1) ≤ (2*R*c*q)^(t+(i+1)) := by
  have h1 : (M*L)^t ≤ (c*q)^t := Nat.pow_le_pow_left hML t
  have h2 : e^i ≤ q^i := Nat.pow_le_pow_left heq i
  calc M^t * L^(t+1) * e^(i+1) = (M*L)^t * (L*e) * e^i := by ring
    _ ≤ (c*q)^t * (2*R*q) * q^i := Nat.mul_le_mul (Nat.mul_le_mul h1 hLe) h2
    _ = (2*R) * c^t * q^(t+(i+1)) := by ring
    _ ≤ (2*R)^(t+(i+1)) * c^(t+(i+1)) * q^(t+(i+1)) := by
        have a1 : 2*R ≤ (2*R)^(t+(i+1)) := by
          calc 2*R = (2*R)^1 := (pow_one _).symm
            _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
        have a3 : c^t ≤ c^(t+(i+1)) := Nat.pow_le_pow_right hc (by omega)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a1 a3)
    _ = (2*R*c*q)^(t+(i+1)) := by ring

theorem pickK (M q : Nat) (hM : 1 ≤ M) (hMq : M ≤ q) :
    ∃ K, 2 ≤ K ∧ 2*q ≤ K*K*M ∧ K*K*M ≤ 8*q := by
  have hex : ∃ K, 2*q ≤ K*K*M := ⟨2*q, by nlinarith⟩
  classical
  let K := Nat.find hex
  have hK : 2*q ≤ K*K*M := Nat.find_spec hex
  have hK2 : 2 ≤ K := by
    by_contra h
    have : K ≤ 1 := by omega
    have : K*K*M ≤ 1*1*M := by gcongr
    omega
  have hmin : ¬ 2*q ≤ (K-1)*(K-1)*M := Nat.find_min hex (by omega)
  refine ⟨K, hK2, hK, ?_⟩
  have hk : K ≤ 2*(K-1) := by omega
  have : K*K*M ≤ (2*(K-1))*(2*(K-1))*M := by gcongr
  nlinarith

theorem pickKb (q j e : Nat) (he : 1 ≤ e) (hj : 1 ≤ j) (heq : e < q) :
    ∃ K, 1 ≤ K ∧ q*j ≤ K*e ∧ K*e ≤ (j+1)*q := by
  have hex : ∃ K, q*j ≤ K*e := ⟨q*j, Nat.le_mul_of_pos_right _ he⟩
  classical
  let K := Nat.find hex
  have hK : q*j ≤ K*e := Nat.find_spec hex
  have hK1 : 1 ≤ K := by
    by_contra h
    have : K = 0 := by omega
    rw [this] at hK
    have : 0 < q*j := Nat.mul_pos (by omega) (by omega)
    omega
  have hmin : ¬ q*j ≤ (K-1)*e := Nat.find_min hex (by omega)
  refine ⟨K, hK1, hK, ?_⟩
  have e1 : K*e = (K-1)*e + e := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hK1]
  nlinarith

theorem floor_le (L K : Nat) (hK : 1 ≤ K) (hL : 2*K-1 ≤ L) :
    1 ≤ L / (2*K-1) ∧ L ≤ 4*K*(L / (2*K-1)) := by
  have hp : 0 < 2*K-1 := by omega
  have h1 : 1 ≤ L / (2*K-1) := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  refine ⟨h1, ?_⟩
  have h2 := Nat.lt_div_mul_add (a := L) hp
  set L' := L / (2*K-1)
  have : (2*K-1) ≤ (2*K-1) * L' := Nat.le_mul_of_pos_right _ h1
  have : L' * (2*K-1) ≤ 2*K*L' := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  nlinarith

abbrev Z := Nat × Nat × Nat

def cellA (t : Z) (u : Nat × Nat) : Z := (t.1, t.2.1 + u.1, t.2.2 + u.2)

def Dm (m n : Nat) (z : Z) : Prop := z.1 < m ∧ z.2.1 < n ∧ z.2.2 < n

def IsDn (m n : Nat) (D : Z → Prop) : Prop :=
  (∀ z, D z → Dm m n z) ∧ ∀ z w, D w → z.1 = w.1 → z.2.1 ≤ w.2.1 → z.2.2 ≤ w.2.2 → D z

def DnL (L : Nat) (S : Nat × Nat → Prop) : Prop :=
  (∀ u, S u → u.1 < L ∧ u.2 < L) ∧ ∀ u w, S w → u.1 ≤ w.1 → u.2 ≤ w.2 → S u

def Wd (B : Z → Prop) (A : Finset Z) (ch : Z → Nat × Nat → Prop) (z : Z) : Prop :=
  B z ∨ ∃ t ∈ A, ∃ u, ch t u ∧ z = cellA t u

def Inv (m n R : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl) (k : Nat)
    (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat) : Prop :=
  (∀ ch : Z → Nat × Nat → Prop, (∀ t ∈ A, DnL L (ch t)) →
     IsDn m n (Wd B A ch) ∧ ∀ i < k, ROK R P y (Γ (Wd B A ch)) i) ∧
  (∀ t ∈ A, ∀ t' ∈ A, ∀ u u' : Nat × Nat, u.1 < L → u.2 < L → u'.1 < L → u'.2 < L →
     cellA t u = cellA t' u' → t = t') ∧
  (∀ t ∈ A, ∀ u : Nat × Nat, u.1 < L → u.2 < L → ¬ B (cellA t u) ∧ Dm m n (cellA t u))

theorem cellA_zero (t : Z) : cellA t (0,0) = t := by
  simp [cellA]

theorem cellA_inj (t : Z) (u u' : Nat × Nat) (h : cellA t u = cellA t u') : u = u' := by
  simp only [cellA, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

theorem cellA_cellA (t : Z) (o w : Nat × Nat) :
    cellA (cellA t o) w = cellA t (o.1 + w.1, o.2 + w.2) := by
  simp [cellA, Nat.add_assoc]

def GHyp (m n R e q : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z) (V : Finset (Nat × Nat)) : Prop :=
  (∀ v D D', IsDn m n D → IsDn m n D' → (D (loc v) ↔ D' (loc v)) →
      Γ D v.1 v.2 = Γ D' v.1 v.2) ∧
  (∀ z, Dm m n z → ∃ v ∈ V, ∀ D D', IsDn m n D → IsDn m n D' → D z → ¬ D' z →
      Γ D v.1 v.2 ≠ Γ D' v.1 v.2) ∧
  (∀ y D, IsDn m n D → Lgl R e P y (Γ D) → ∑ i ∈ Finset.range R, (P (hst y i)).length ≤ q) ∧
  (∀ y D D', IsDn m n D → IsDn m n D' → Lgl R e P y (Γ D) → Lgl R e P y (Γ D') →
      ∀ v ∈ V, Γ D v.1 v.2 = Γ D' v.1 v.2)

theorem ch0_dn (L : Nat) : DnL L (fun _ => False) := ⟨fun _ h => h.elim, fun _ _ h => h.elim⟩

theorem few (m n R e q : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z) (V : Finset (Nat × Nat)) (hG : GHyp m n R e q P Γ loc V)
    (k : Nat) (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat)
    (hI : Inv m n R P Γ k y B A L) (hk : k ≤ R)
    (hbl : ∑ i ∈ Finset.range k, nb (y i) ≤ e) (hL : 1 ≤ L) : A.card ≤ q := by
  by_contra hlt
  push_neg at hlt
  let ch0 : Z → Nat × Nat → Prop := fun _ _ => False
  obtain ⟨hD0, hR0⟩ := hI.1 ch0 (fun t _ => ch0_dn L)
  obtain ⟨ys, _, hL0⟩ := ext_truth R e P (Γ (Wd B A ch0)) (R - k) k y (by omega) hR0 hbl
  have hsum := hG.2.2.1 ys _ hD0 hL0
  let S : Finset Z := (Finset.range R).biUnion (fun i => (P (hst ys i)).toFinset.image loc)
  have hS : S.card ≤ q := by
    refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum (fun i _ => ?_)) hsum)
    exact le_trans Finset.card_image_le (List.toFinset_card_le _)
  obtain ⟨t, htA, htS⟩ : ∃ t ∈ A, t ∉ S := by
    by_contra h
    push_neg at h
    have : A.card ≤ S.card := Finset.card_le_card (fun x hx => h x hx)
    omega
  let ch1 : Z → Nat × Nat → Prop := fun t' u => t' = t ∧ u = (0,0)
  have hch1 : ∀ t' ∈ A, DnL L (ch1 t') := by
    intro t' _
    refine ⟨fun u h => ?_, fun u w h h1 h2 => ?_⟩
    · rw [h.2]; exact ⟨hL, hL⟩
    · refine ⟨h.1, ?_⟩
      have := h.2
      rw [this] at h1 h2
      exact Prod.ext (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)
  obtain ⟨hD1, -⟩ := hI.1 ch1 hch1
  have key : ∀ z, z ≠ t → (Wd B A ch1 z ↔ Wd B A ch0 z) := by
    intro z hz
    constructor
    · rintro (h | ⟨t', _, u, ⟨h1, h2⟩, h3⟩)
      · exact Or.inl h
      · exfalso; apply hz; rw [h3, h1, h2, cellA_zero]
    · rintro (h | ⟨_, _, _, h, _⟩)
      · exact Or.inl h
      · exact h.elim
  have h1t : Wd B A ch1 t := Or.inr ⟨t, htA, (0,0), ⟨rfl, rfl⟩, (cellA_zero t).symm⟩
  have hBt := hI.2.2 t htA (0,0) hL hL
  rw [cellA_zero] at hBt
  have h0t : ¬ Wd B A ch0 t := by
    rintro (h | ⟨_, _, _, h, _⟩)
    · exact hBt.1 h
    · exact h
  have hL1 : Lgl R e P ys (Γ (Wd B A ch1)) := by
    refine lgl_transfer R e P ys _ _ 0 hL0 (fun i hi => absurd hi (Nat.not_lt_zero _)) ?_
    intro i _ hi v hv
    apply hG.1 v _ _ hD1 hD0
    apply key
    intro h
    apply htS
    rw [← h]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
      Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, rfl⟩⟩
  obtain ⟨v, hvV, hv⟩ := hG.2.1 t hBt.2
  exact hv _ _ hD1 hD0 h1t h0t (hG.2.2.2 ys _ _ hD1 hD0 hL1 hL0 v hvV)

theorem last (m n R e q : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z) (V : Finset (Nat × Nat)) (hG : GHyp m n R e q P Γ loc V)
    (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat) (hR : 1 ≤ R)
    (hI : Inv m n R P Γ (R-1) y B A L)
    (hbl : ∑ i ∈ Finset.range (R-1), nb (y i) ≤ e) : A.card * (L * L) ≤ q := by
  by_contra hlt
  push_neg at hlt
  let ch0 : Z → Nat × Nat → Prop := fun _ _ => False
  obtain ⟨hD0, hR0⟩ := hI.1 ch0 (fun t _ => ch0_dn L)
  obtain ⟨ys, hys, hL0⟩ := ext_truth R e P (Γ (Wd B A ch0)) 1 (R-1) y (by omega) hR0 hbl
  have hsum := hG.2.2.1 ys _ hD0 hL0
  let bank := P (hst y (R-1))
  have hhs : hst ys (R-1) = hst y (R-1) := hst_congr _ _ _ hys
  have hbank : bank.length ≤ q := by
    refine le_trans ?_ hsum
    have := Finset.single_le_sum (f := fun i => (P (hst ys i)).length)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (show R-1 < R by omega))
    rw [hhs] at this
    exact this
  let cells : Finset Z := (A ×ˢ (Finset.range L ×ˢ Finset.range L)).image (fun p => cellA p.1 p.2)
  have hcard : cells.card = A.card * (L * L) := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range]
    intro p hp p' hp' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hp'
    have ht := hI.2.1 p.1 hp.1 p'.1 hp'.1 p.2 p'.2 hp.2.1 hp.2.2 hp'.2.1 hp'.2.2 h
    simp only at h
    rw [ht] at h
    exact Prod.ext ht (cellA_inj _ _ _ h)
  let S : Finset Z := bank.toFinset.image loc
  have hS : S.card ≤ q := le_trans Finset.card_image_le (le_trans (List.toFinset_card_le _) hbank)
  obtain ⟨z, hzC, hzS⟩ : ∃ z ∈ cells, z ∉ S := by
    by_contra h
    push_neg at h
    have : cells.card ≤ S.card := Finset.card_le_card (fun x hx => h x hx)
    omega
  obtain ⟨⟨t, u⟩, hp, rfl⟩ := Finset.mem_image.mp hzC
  simp only [Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨htA, hu1, hu2⟩ := hp
  let ch1 : Z → Nat × Nat → Prop := fun t' w => t' = t ∧ w.1 ≤ u.1 ∧ w.2 ≤ u.2
  let ch2 : Z → Nat × Nat → Prop := fun t' w => (t' = t ∧ w.1 ≤ u.1 ∧ w.2 ≤ u.2) ∧ w ≠ u
  have hch1 : ∀ t' ∈ A, DnL L (ch1 t') := by
    intro t' _
    refine ⟨fun w h => ⟨by omega, by omega⟩, fun w w' h h1 h2 => ⟨h.1, by omega, by omega⟩⟩
  have hch2 : ∀ t' ∈ A, DnL L (ch2 t') := by
    intro t' _
    refine ⟨fun w h => ⟨by omega, by omega⟩, fun w w' h h1 h2 => ⟨⟨h.1.1, by omega, by omega⟩, ?_⟩⟩
    intro hw
    apply h.2
    rw [hw] at h1 h2
    exact Prod.ext (by omega) (by omega)
  obtain ⟨hD1, hR1⟩ := hI.1 ch1 hch1
  obtain ⟨hD2, hR2⟩ := hI.1 ch2 hch2
  have key : ∀ x, x ≠ cellA t u → (Wd B A ch2 x ↔ Wd B A ch1 x) := by
    intro x hx
    constructor
    · rintro (h | ⟨t', ht', w, hw, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t', ht', w, hw.1, h3⟩
    · rintro (h | ⟨t', ht', w, hw, h3⟩)
      · exact Or.inl h
      · refine Or.inr ⟨t', ht', w, ⟨hw, ?_⟩, h3⟩
        intro hwu
        apply hx
        rw [h3, hw.1, hwu]
  have hBt := hI.2.2 t htA u hu1 hu2
  have h1z : Wd B A ch1 (cellA t u) := Or.inr ⟨t, htA, u, ⟨rfl, le_rfl, le_rfl⟩, rfl⟩
  have h2z : ¬ Wd B A ch2 (cellA t u) := by
    rintro (h | ⟨t', ht', w, hw, h3⟩)
    · exact hBt.1 h
    · obtain ⟨⟨h1, h2, h3'⟩, h4⟩ := hw
      rw [h1] at h3
      exact h4 (cellA_inj _ _ _ h3).symm

  obtain ⟨ys1, hys1, hL1⟩ := ext_truth R e P (Γ (Wd B A ch1)) 1 (R-1) y (by omega) hR1 hbl
  have hhs1 : hst ys1 (R-1) = hst y (R-1) := hst_congr _ _ _ hys1
  have hL2 : Lgl R e P ys1 (Γ (Wd B A ch2)) := by
    refine lgl_transfer R e P ys1 _ _ (R-1) hL1 ?_ ?_
    · intro i hi
      have := hR2 i hi
      unfold ROK at this ⊢
      rw [hys1 i hi, hst_congr ys1 y i (fun j hj => hys1 j (by omega))]
      exact this
    · intro i hi1 hi2 v hv
      have hi : i = R-1 := by omega
      rw [hi, hhs1] at hv
      apply hG.1 v _ _ hD2 hD1
      apply key
      intro h
      apply hzS
      rw [← h]
      exact Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, rfl⟩
  obtain ⟨v, hvV, hv⟩ := hG.2.1 _ hBt.2
  exact hv _ _ hD1 hD2 h1z h2z (hG.2.2.2 ys1 _ _ hD1 hD2 hL1 hL2 v hvV)

def offT (K L' c i : Nat) : Nat × Nat := ((i + c) * L', (K - 1 - i + c) * L')

def chS (K L L' : Nat) (c : Z → Nat) (t : Z) (u : Nat × Nat) : Prop :=
  u.1 < L ∧ u.2 < L ∧ u.1 / L' + u.2 / L' < K - 1 + 2 * c t

open Classical in
noncomputable def newA (A : Finset Z) (K L' : Nat) (c : Z → Nat) (keep : Z → Nat → Prop) :
    Finset Z :=
  ((A ×ˢ Finset.range K).filter (fun p => keep p.1 p.2)).image
    (fun p => cellA p.1 (offT K L' (c p.1) p.2))

def inBox (A' : Finset Z) (L' : Nat) (z : Z) : Prop :=
  ∃ t ∈ A', ∃ w : Nat × Nat, w.1 < L' ∧ w.2 < L' ∧ z = cellA t w

open Classical in
noncomputable def ansF (Γ : (Z → Prop) → Cl) (loc : Nat × Nat → Z) (B' : Z → Prop)
    (A' : Finset Z) (L' : Nat) (v : Nat × Nat) : Option (Fin 3) :=
  if inBox A' L' (loc v) then none else some (Γ B' v.1 v.2)

theorem mem_newA (A : Finset Z) (K L' : Nat) (c : Z → Nat) (keep : Z → Nat → Prop) (t' : Z) :
    t' ∈ newA A K L' c keep ↔ ∃ t ∈ A, ∃ i < K, keep t i ∧ t' = cellA t (offT K L' (c t) i) := by
  unfold newA
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨t, i⟩, ⟨⟨ht, hi⟩, hk⟩, rfl⟩
    exact ⟨t, ht, i, hi, hk, rfl⟩
  · rintro ⟨t, ht, i, hi, hk, rfl⟩
    exact ⟨⟨t, i⟩, ⟨⟨ht, hi⟩, hk⟩, rfl⟩

theorem div_tile (a w L' : Nat) (hL' : 0 < L') (hw : w < L') : (a * L' + w) / L' = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL', Nat.div_eq_of_lt hw, Nat.zero_add]

theorem tile_facts (K L L' c i : Nat) (hL' : 1 ≤ L') (hKL : (2*K-1)*L' ≤ L) (hc : c < K)
    (hi : i < K) (w : Nat × Nat) (hw1 : w.1 < L') (hw2 : w.2 < L') :
    (offT K L' c i).1 + w.1 < L ∧ (offT K L' c i).2 + w.2 < L ∧
    ((offT K L' c i).1 + w.1) / L' = i + c ∧ ((offT K L' c i).2 + w.2) / L' = K - 1 - i + c := by
  unfold offT
  simp only
  have h1 : (i + c + 1) * L' ≤ (2*K-1)*L' := Nat.mul_le_mul_right _ (by omega)
  have h2 : (K - 1 - i + c + 1) * L' ≤ (2*K-1)*L' := Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, ?_, div_tile _ _ _ (by omega) hw1, div_tile _ _ _ (by omega) hw2⟩
  · rw [Nat.add_mul, Nat.one_mul] at h1; omega
  · rw [Nat.add_mul, Nat.one_mul] at h2; omega

theorem zip_map_same {α β γ : Type} (l : List α) (f : α → β) (g : α → γ) :
    ∀ pair ∈ (l.map f).zip (l.map g), ∃ v ∈ l, pair = (f v, g v) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    intro pair hp
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with h | h
    · exact ⟨x, List.mem_cons_self .., h⟩
    · obtain ⟨v, hv, e⟩ := ih pair h
      exact ⟨v, List.mem_cons_of_mem _ hv, e⟩

theorem step_core (m n R : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z)
    (hloc : ∀ v D D', IsDn m n D → IsDn m n D' → (D (loc v) ↔ D' (loc v)) →
      Γ D v.1 v.2 = Γ D' v.1 v.2)
    (k : Nat) (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat)
    (hI : Inv m n R P Γ k y B A L) (K L' : Nat) (hK : 1 ≤ K) (hL' : 1 ≤ L')
    (hKL : (2*K-1)*L' ≤ L) (c : Z → Nat) (hc : ∀ t ∈ A, c t < K) (keep : Z → Nat → Prop)
    (hbl : (∃ v ∈ P (hst y k), inBox (newA A K L' c keep) L' (loc v)) → k+1 < R) :
    Inv m n R P Γ (k+1)
      (Function.update y k ((P (hst y k)).map
        (ansF Γ loc (Wd B A (chS K L L' c)) (newA A K L' c keep) L')))
      (Wd B A (chS K L L' c)) (newA A K L' c keep) L' := by
  set A' := newA A K L' c keep with hA'
  set B' := Wd B A (chS K L L' c) with hB'
  set y' := Function.update y k ((P (hst y k)).map (ansF Γ loc B' A' L')) with hy'
  have hy'lt : ∀ i < k, y' i = y i := fun i hi => by
    rw [hy']; exact Function.update_of_ne (by omega) _ _
  have hst' : ∀ i ≤ k, hst y' i = hst y i := fun i hi =>
    hst_congr _ _ _ (fun j hj => hy'lt j (by omega))
  have hy'k : y' k = (P (hst y k)).map (ansF Γ loc B' A' L') := by
    rw [hy']; exact Function.update_self _ _ _
  have hchS : ∀ t ∈ A, DnL L (chS K L L' c t) := by
    intro t _
    refine ⟨fun u h => ⟨h.1, h.2.1⟩, fun u w h h1 h2 => ⟨by have := h.1; omega,
      by have := h.2.1; omega, ?_⟩⟩
    have := h.2.2
    have e1 : u.1 / L' ≤ w.1 / L' := Nat.div_le_div_right h1
    have e2 : u.2 / L' ≤ w.2 / L' := Nat.div_le_div_right h2
    omega
  obtain ⟨hDB', -⟩ := hI.1 _ hchS
  have hmemA' := mem_newA A K L' c keep

  refine ⟨?_, ?_, ?_⟩
  · intro ch' hch'
    let ch : Z → Nat × Nat → Prop := fun t u => chS K L L' c t u ∨
      ∃ i < K, keep t i ∧ ∃ w, ch' (cellA t (offT K L' (c t) i)) w ∧
        u = ((offT K L' (c t) i).1 + w.1, (offT K L' (c t) i).2 + w.2)
    have hch : ∀ t ∈ A, DnL L (ch t) := by
      intro t ht
      have hct := hc t ht
      refine ⟨?_, ?_⟩
      · rintro u (h | ⟨i, hi, hk, w, hw, rfl⟩)
        · exact ⟨h.1, h.2.1⟩
        · have hmem : cellA t (offT K L' (c t) i) ∈ A' := (hmemA' _).mpr ⟨t, ht, i, hi, hk, rfl⟩
          have hb := (hch' _ hmem).1 w hw
          have := tile_facts K L L' (c t) i hL' hKL hct hi w hb.1 hb.2
          exact ⟨this.1, this.2.1⟩
      · rintro u' u (h | ⟨i, hi, hk, w, hw, rfl⟩) h1 h2
        · exact Or.inl ((hchS t ht).2 u' u h h1 h2)
        · have hmem : cellA t (offT K L' (c t) i) ∈ A' := (hmemA' _).mpr ⟨t, ht, i, hi, hk, rfl⟩
          have hb := (hch' _ hmem).1 w hw
          have tf := tile_facts K L L' (c t) i hL' hKL hct hi w hb.1 hb.2
          simp only at h1 h2
          by_cases hlt : u'.1 / L' + u'.2 / L' < K - 1 + 2 * c t
          · exact Or.inl ⟨by omega, by omega, hlt⟩
          · right
            have e1 : u'.1 / L' ≤ ((offT K L' (c t) i).1 + w.1) / L' := Nat.div_le_div_right h1
            have e2 : u'.2 / L' ≤ ((offT K L' (c t) i).2 + w.2) / L' := Nat.div_le_div_right h2
            rw [tf.2.2.1] at e1
            rw [tf.2.2.2] at e2
            have a1 : u'.1 / L' = i + c t := by omega
            have a2 : u'.2 / L' = K - 1 - i + c t := by omega
            have m1 := Nat.div_add_mod u'.1 L'
            have m2 := Nat.div_add_mod u'.2 L'
            have r1 := Nat.mod_lt u'.1 (show 0 < L' by omega)
            have r2 := Nat.mod_lt u'.2 (show 0 < L' by omega)
            rw [a1] at m1
            rw [a2] at m2
            refine ⟨i, hi, hk, (u'.1 % L', u'.2 % L'), ?_, ?_⟩
            · apply (hch' _ hmem).2 _ w hw
              · simp only [offT] at h1 ⊢
                nlinarith
              · simp only [offT] at h2 ⊢
                nlinarith
            · simp only [offT]
              refine Prod.ext ?_ ?_
              · simp only; rw [Nat.mul_comm]; omega
              · simp only; rw [Nat.mul_comm (K - 1 - i + c t)]; omega
    have heq : Wd B' A' ch' = Wd B A ch := by
      funext z
      apply propext
      constructor
      · rintro (h | ⟨t', ht', w, hw, rfl⟩)
        · rcases h with h | ⟨t, ht, u, hu, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨t, ht, u, Or.inl hu, rfl⟩
        · obtain ⟨t, ht, i, hi, hk, rfl⟩ := (hmemA' t').mp ht'
          exact Or.inr ⟨t, ht, _, Or.inr ⟨i, hi, hk, w, hw, rfl⟩, cellA_cellA _ _ _⟩
      · rintro (h | ⟨t, ht, u, hu, rfl⟩)
        · exact Or.inl (Or.inl h)
        · rcases hu with hu | ⟨i, hi, hk, w, hw, rfl⟩
          · exact Or.inl (Or.inr ⟨t, ht, u, hu, rfl⟩)
          · refine Or.inr ⟨cellA t (offT K L' (c t) i), (hmemA' _).mpr ⟨t, ht, i, hi, hk, rfl⟩,
              w, hw, (cellA_cellA _ _ _).symm⟩
    obtain ⟨hD, hR⟩ := hI.1 ch hch
    rw [heq]
    refine ⟨hD, ?_⟩
    intro i hi
    rcases Nat.lt_or_ge i k with h | h
    · have := hR i h
      unfold ROK at this ⊢
      rw [hy'lt i h, hst' i (by omega)]
      exact this
    · have hik : i = k := by omega
      subst hik
      unfold ROK
      rw [hy'k, hst' i le_rfl]
      refine ⟨by simp, ?_⟩
      intro pair hp
      obtain ⟨v, hv, rfl⟩ := zip_map_same _ _ _ pair hp
      simp only [ansF]
      split_ifs with hb
      · right; exact ⟨hbl ⟨v, hv, hb⟩, rfl⟩
      · left
        congr 1
        rw [← heq]
        apply hloc v _ _ hDB' (by rw [heq]; exact hD)
        constructor
        · exact fun h => Or.inl h
        · rintro (h | ⟨t', ht', w, hw, h3⟩)
          · exact h
          · exfalso; apply hb
            exact ⟨t', ht', w, (hch' t' ht').1 w hw |>.1, (hch' t' ht').1 w hw |>.2, h3⟩
  · intro t1' h1 t2' h2 w1 w2 a1 a2 b1 b2 h
    obtain ⟨t1, ht1, i1, hi1, -, rfl⟩ := (hmemA' t1').mp h1
    obtain ⟨t2, ht2, i2, hi2, -, rfl⟩ := (hmemA' t2').mp h2
    rw [cellA_cellA, cellA_cellA] at h
    have f1 := tile_facts K L L' (c t1) i1 hL' hKL (hc t1 ht1) hi1 w1 a1 a2
    have f2 := tile_facts K L L' (c t2) i2 hL' hKL (hc t2 ht2) hi2 w2 b1 b2
    have ht := hI.2.1 t1 ht1 t2 ht2 _ _ f1.1 f1.2.1 f2.1 f2.2.1 h
    subst ht
    have hu := cellA_inj _ _ _ h
    have hx : (offT K L' (c t1) i1).1 + w1.1 = (offT K L' (c t1) i2).1 + w2.1 :=
      congrArg Prod.fst hu
    have g1 := f1.2.2.1
    have g2 := f2.2.2.1
    rw [hx] at g1
    have : i1 = i2 := by omega
    rw [this]
  · intro t' ht' w hw1 hw2
    obtain ⟨t, ht, i, hi, -, rfl⟩ := (hmemA' t').mp ht'
    rw [cellA_cellA]
    have f := tile_facts K L L' (c t) i hL' hKL (hc t ht) hi w hw1 hw2
    have hold := hI.2.2 t ht ((offT K L' (c t) i).1 + w.1, (offT K L' (c t) i).2 + w.2) f.1 f.2.1
    refine ⟨?_, hold.2⟩
    rintro (h | ⟨t2, ht2, u2, hu2, h3⟩)
    · exact hold.1 h
    · have e := hI.2.1 t ht t2 ht2 _ u2 f.1 f.2.1 hu2.1 hu2.2.1 h3
      subst e
      have := cellA_inj _ _ _ h3
      rw [← this] at hu2
      have g := hu2.2.2
      rw [f.2.2.1, f.2.2.2] at g
      omega

noncomputable def cP {α : Type} (p : α → Prop) (l : List α) : Nat :=
  l.countP (fun v => @decide (p v) (Classical.propDecidable _))

open Classical in
theorem cP_cons {α : Type} (p : α → Prop) (x : α) (l : List α) :
    cP p (x :: l) = cP p l + (if p x then 1 else 0) := by
  unfold cP
  rw [List.countP_cons]
  by_cases h : p x <;> simp [h]

theorem cP_nil {α : Type} (p : α → Prop) : cP p ([] : List α) = 0 := by simp [cP]

open Classical in
theorem cP_union {α β : Type} (I : Finset β) (p : β → α → Prop) (l : List α) :
    cP (fun v => ∃ a ∈ I, p a v) l ≤ ∑ a ∈ I, cP (p a) l := by
  induction l with
  | nil => simp [cP_nil]
  | cons x l ih =>
    rw [cP_cons]
    simp_rw [cP_cons]
    rw [Finset.sum_add_distrib]
    apply Nat.add_le_add ih
    split_ifs with h
    · obtain ⟨a, ha, hp⟩ := h
      have := Finset.single_le_sum (f := fun a => if p a x then 1 else 0)
        (fun _ _ => Nat.zero_le _) ha
      simp only [hp, if_true] at this
      exact this
    · exact Nat.zero_le _

open Classical in
theorem cP_disj {α β : Type} (I : Finset β) (p : β → α → Prop) (l : List α)
    (h : ∀ v, ∀ a ∈ I, ∀ b ∈ I, p a v → p b v → a = b) :
    ∑ a ∈ I, cP (p a) l ≤ l.length := by
  induction l with
  | nil => simp [cP_nil]
  | cons x l ih =>
    simp_rw [cP_cons]
    rw [Finset.sum_add_distrib, List.length_cons]
    apply Nat.add_le_add ih
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact h x a ha.1 b hb.1 ha.2 hb.2

open Classical in
theorem cP_hits {α β : Type} (I : Finset β) (p : β → α → Prop) (l : List α) :
    (I.filter (fun a => ∃ v ∈ l, p a v)).card ≤ ∑ a ∈ I, cP (p a) l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp_rw [cP_cons]
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    simp only [Nat.cast_id]
    calc (I.filter (fun a => ∃ v ∈ x :: l, p a v)).card
        ≤ ((I.filter (fun a => ∃ v ∈ l, p a v)) ∪ (I.filter (fun a => p a x))).card := by
          apply Finset.card_le_card
          intro a ha
          rw [Finset.mem_filter] at ha
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          obtain ⟨v, hv, hp⟩ := ha.2
          rcases List.mem_cons.mp hv with h | h
          · right; rw [h] at hp; exact ⟨ha.1, hp⟩
          · left; exact ⟨ha.1, v, h, hp⟩
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right ih _

theorem cP_hits' {α β : Type} (I : Finset β) (p : β → α → Prop) (l : List α) (S : Finset β)
    (hS : S ⊆ I) (hS2 : ∀ a ∈ S, ∃ v ∈ l, p a v) :
    S.card ≤ ∑ a ∈ I, cP (p a) l := by
  classical
  refine le_trans (Finset.card_le_card ?_) (cP_hits I p l)
  intro a ha
  exact Finset.mem_filter.mpr ⟨hS ha, hS2 a ha⟩

theorem cP_mono {α : Type} (p p' : α → Prop) (l : List α) (h : ∀ v ∈ l, p v → p' v) :
    cP p l ≤ cP p' l := by
  unfold cP
  apply List.countP_mono_left
  intro v hv hp
  simp only [decide_eq_true_eq] at hp ⊢
  exact h v hv hp

theorem cP_zero {α : Type} (p : α → Prop) (l : List α) (h : ∀ v ∈ l, ¬ p v) : cP p l = 0 := by
  unfold cP
  rw [List.countP_eq_zero]
  intro v hv
  simpa using h v hv

open Classical in
theorem nb_cons (x : Option (Fin 3)) (l : Yl) : nb (x :: l) = nb l + (if x = none then 1 else 0) := by
  unfold nb
  rw [List.filter_cons]
  by_cases h : x = none <;> simp [h]

theorem nb_ans (Γ : (Z → Prop) → Cl) (loc : Nat × Nat → Z) (B' : Z → Prop) (A' : Finset Z)
    (L' : Nat) (l : List (Nat × Nat)) :
    nb (l.map (ansF Γ loc B' A' L')) = cP (fun v => inBox A' L' (loc v)) l := by
  induction l with
  | nil => simp [nb, cP_nil]
  | cons x l ih =>
    rw [List.map_cons, nb_cons, cP_cons, ih]
    unfold ansF
    by_cases h : inBox A' L' (loc x) <;> simp [h]

def hitT (loc : Nat × Nat → Z) (t : Z) (K L' cc i : Nat) (v : Nat × Nat) : Prop :=
  ∃ w : Nat × Nat, w.1 < L' ∧ w.2 < L' ∧ loc v = cellA (cellA t (offT K L' cc i)) w

theorem tiles_disj (m n R : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (k : Nat) (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat)
    (hI : Inv m n R P Γ k y B A L) (loc : Nat × Nat → Z) (K L' : Nat) (hL' : 1 ≤ L')
    (hKL : (2*K-1)*L' ≤ L) (v : Nat × Nat) (t t2 : Z) (cc cc2 i i2 : Nat)
    (ht : t ∈ A) (ht2 : t2 ∈ A) (hcc : cc < K) (hcc2 : cc2 < K) (hi : i < K) (hi2 : i2 < K)
    (h1 : hitT loc t K L' cc i v) (h2 : hitT loc t2 K L' cc2 i2 v) :
    t = t2 ∧ cc = cc2 ∧ i = i2 := by
  obtain ⟨w, a1, a2, e1⟩ := h1
  obtain ⟨w2, b1, b2, e2⟩ := h2
  rw [e1, cellA_cellA, cellA_cellA] at e2
  have f1 := tile_facts K L L' cc i hL' hKL hcc hi w a1 a2
  have f2 := tile_facts K L L' cc2 i2 hL' hKL hcc2 hi2 w2 b1 b2
  have htt := hI.2.1 t ht t2 ht2 _ _ f1.1 f1.2.1 f2.1 f2.2.1 e2
  subst htt
  have hu := cellA_inj _ _ _ e2
  have hx := congrArg Prod.fst hu
  have hy := congrArg Prod.snd hu
  simp only at hx hy
  have g1 := f1.2.2.1
  have g2 := f1.2.2.2
  rw [hx] at g1
  rw [hy] at g2
  rw [f2.2.2.1] at g1
  rw [f2.2.2.2] at g2
  refine ⟨rfl, by omega, by omega⟩

theorem argminK (K : Nat) (hK : 1 ≤ K) (f : Nat → Nat) :
    ∃ c0 < K, K * f c0 ≤ ∑ cc ∈ Finset.range K, f cc := by
  obtain ⟨c0, hc0, hmin⟩ := Finset.exists_min_image (Finset.range K) f ⟨0, by simp; omega⟩
  refine ⟨c0, Finset.mem_range.mp hc0, ?_⟩
  calc K * f c0 = ∑ _cc ∈ Finset.range K, f c0 := by simp
    _ ≤ ∑ cc ∈ Finset.range K, f cc := Finset.sum_le_sum (fun cc hcc => hmin cc hcc)

theorem sum_bound (m n R : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (k : Nat) (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat)
    (hI : Inv m n R P Γ k y B A L) (loc : Nat × Nat → Z) (K L' : Nat) (hK : 1 ≤ K) (hL' : 1 ≤ L')
    (hKL : (2*K-1)*L' ≤ L) (bank : List (Nat × Nat)) :
    ∃ c : Z → Nat, (∀ t ∈ A, c t < K) ∧
      K * ∑ p ∈ A ×ˢ Finset.range K, cP (hitT loc p.1 K L' (c p.1) p.2) bank ≤ bank.length := by
  have hc0 : ∀ t, ∃ c0 < K, K * (∑ i ∈ Finset.range K, cP (hitT loc t K L' c0 i) bank) ≤
      ∑ cc ∈ Finset.range K, ∑ i ∈ Finset.range K, cP (hitT loc t K L' cc i) bank :=
    fun t => argminK K hK _
  choose c hc hcmin using hc0
  refine ⟨c, fun t _ => hc t, ?_⟩
  rw [Finset.sum_product, Finset.mul_sum]
  calc ∑ t ∈ A, K * ∑ i ∈ Finset.range K, cP (hitT loc t K L' (c t) i) bank
      ≤ ∑ t ∈ A, ∑ cc ∈ Finset.range K, ∑ i ∈ Finset.range K, cP (hitT loc t K L' cc i) bank :=
        Finset.sum_le_sum (fun t _ => hcmin t)
    _ = ∑ p ∈ A ×ˢ (Finset.range K ×ˢ Finset.range K),
          cP (hitT loc p.1 K L' p.2.1 p.2.2) bank := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_product]
    _ ≤ bank.length := by
        apply cP_disj
        intro v a ha b hb h1 h2
        simp only [Finset.mem_product, Finset.mem_range] at ha hb
        obtain ⟨e1, e2, e3⟩ := tiles_disj m n R P Γ k y B A L hI loc K L' hL' hKL v a.1 b.1
          a.2.1 b.2.1 a.2.2 b.2.2 ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2 h1 h2
        exact Prod.ext e1 (Prod.ext e2 e3)

theorem newA_card_ge (m n R : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (k : Nat) (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat)
    (hI : Inv m n R P Γ k y B A L) (K L' : Nat) (hL' : 1 ≤ L')
    (hKL : (2*K-1)*L' ≤ L) (c : Z → Nat) (hc : ∀ t ∈ A, c t < K) (keep : Z → Nat → Prop)
    (S : Finset (Z × Nat)) (hS : ∀ p ∈ S, p.1 ∈ A ∧ p.2 < K ∧ keep p.1 p.2) :
    S.card ≤ (newA A K L' c keep).card := by
  classical
  unfold newA
  rw [Finset.card_image_of_injOn]
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hS p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_range.mpr h2⟩, h3⟩
  intro p hp p' hp' h
  simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq] at hp hp'
  simp only at h
  have f1 := tile_facts K L L' (c p.1) p.2 hL' hKL (hc p.1 hp.1.1) hp.1.2 (0,0) (by simp; omega) (by simp; omega)
  have f2 := tile_facts K L L' (c p'.1) p'.2 hL' hKL (hc p'.1 hp'.1.1) hp'.1.2 (0,0) (by simp; omega) (by simp; omega)
  simp only [Nat.add_zero] at f1 f2
  have ht := hI.2.1 p.1 hp.1.1 p'.1 hp'.1.1 _ _ f1.1 f1.2.1 f2.1 f2.2.1 h
  rw [ht] at h f1
  have hu := cellA_inj _ _ _ h
  have g1 := f1.2.2.1
  rw [congrArg Prod.fst hu, f2.2.2.1] at g1
  exact Prod.ext ht (by omega)

theorem bank_le (m n R e q : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z) (V : Finset (Nat × Nat)) (hG : GHyp m n R e q P Γ loc V)
    (k : Nat) (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat)
    (hI : Inv m n R P Γ k y B A L) (hk : k < R)
    (hbl : ∑ i ∈ Finset.range k, nb (y i) ≤ e) : (P (hst y k)).length ≤ q := by
  obtain ⟨hD0, hR0⟩ := hI.1 (fun _ _ => False) (fun t _ => ch0_dn L)
  obtain ⟨ys, hys, hL0⟩ := ext_truth R e P _ (R - k) k y (by omega) hR0 hbl
  have hsum := hG.2.2.1 ys _ hD0 hL0
  have hhs : hst ys k = hst y k := hst_congr _ _ _ hys
  refine le_trans ?_ hsum
  have := Finset.single_le_sum (f := fun i => (P (hst ys i)).length)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  rw [hhs] at this
  exact this

theorem step_truth (m n R : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z)
    (hloc : ∀ v D D', IsDn m n D → IsDn m n D' → (D (loc v) ↔ D' (loc v)) →
      Γ D v.1 v.2 = Γ D' v.1 v.2)
    (k : Nat) (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat)
    (hI : Inv m n R P Γ k y B A L) (K L' : Nat) (hK : 1 ≤ K) (hL' : 1 ≤ L')
    (hKL : (2*K-1)*L' ≤ L) :
    ∃ y' B' A', Inv m n R P Γ (k+1) y' B' A' L' ∧ (∀ i < k, y' i = y i) ∧ nb (y' k) = 0 ∧
      K*K*A.card ≤ K*A'.card + (P (hst y k)).length := by
  classical
  set bank := P (hst y k) with hbank
  obtain ⟨c, hc, hsum⟩ := sum_bound m n R P Γ k y B A L hI loc K L' hK hL' hKL bank
  let keep : Z → Nat → Prop := fun t i => ¬ ∃ v ∈ bank, hitT loc t K L' (c t) i v
  have hnot : ∀ v ∈ bank, ¬ inBox (newA A K L' c keep) L' (loc v) := by
    rintro v hv ⟨t', ht', w, hw1, hw2, he⟩
    obtain ⟨t, ht, i, hi, hk, rfl⟩ := (mem_newA A K L' c keep t').mp ht'
    exact hk ⟨v, hv, w, hw1, hw2, he⟩
  refine ⟨_, _, _, step_core m n R P Γ loc hloc k y B A L hI K L' hK hL' hKL c hc keep
    (fun ⟨v, hv, h⟩ => absurd h (hnot v hv)), ?_, ?_, ?_⟩
  · intro i hi; exact Function.update_of_ne (by omega) _ _
  · rw [Function.update_self, nb_ans]; exact cP_zero _ _ hnot
  · let S := (A ×ˢ Finset.range K).filter (fun p => keep p.1 p.2)
    let H := (A ×ˢ Finset.range K).filter
      (fun p => ∃ v ∈ bank, hitT loc p.1 K L' (c p.1) p.2 v)
    have hS : S.card ≤ (newA A K L' c keep).card :=
      newA_card_ge m n R P Γ k y B A L hI K L' hL' hKL c hc keep S (fun p hp => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        obtain ⟨a, b⟩ := Finset.mem_product.mp h1
        exact ⟨a, Finset.mem_range.mp b, h2⟩)
    have hsub : A ×ˢ Finset.range K ⊆ S ∪ H := by
      intro x hx
      by_cases h : keep x.1 x.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, not_not.mp h⟩)
    have hc2 : (A ×ˢ Finset.range K).card ≤ S.card + H.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_product, Finset.card_range] at hc2
    have h3 : K * H.card ≤ bank.length :=
      le_trans (Nat.mul_le_mul_left _ (cP_hits' (A ×ˢ Finset.range K)
        (fun p v => hitT loc p.1 K L' (c p.1) p.2 v) bank H (Finset.filter_subset _ _)
        (fun a ha => (Finset.mem_filter.mp ha).2))) hsum
    calc K*K*A.card = K*(A.card*K) := by ring
      _ ≤ K*(S.card + H.card) := Nat.mul_le_mul_left _ hc2
      _ = K*S.card + K*H.card := by ring
      _ ≤ K*(newA A K L' c keep).card + bank.length :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hS) h3

theorem step_blank (m n R : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z)
    (hloc : ∀ v D D', IsDn m n D → IsDn m n D' → (D (loc v) ↔ D' (loc v)) →
      Γ D v.1 v.2 = Γ D' v.1 v.2)
    (k : Nat) (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat)
    (hI : Inv m n R P Γ k y B A L) (K L' : Nat) (hK : 1 ≤ K) (hL' : 1 ≤ L')
    (hKL : (2*K-1)*L' ≤ L) (hk1 : k + 1 < R) :
    ∃ y' B' A', Inv m n R P Γ (k+1) y' B' A' L' ∧ (∀ i < k, y' i = y i) ∧
      K * nb (y' k) ≤ (P (hst y k)).length ∧ K * A.card ≤ A'.card := by
  classical
  set bank := P (hst y k) with hbank
  obtain ⟨c, hc, hsum⟩ := sum_bound m n R P Γ k y B A L hI loc K L' hK hL' hKL bank
  let keep : Z → Nat → Prop := fun _ _ => True
  refine ⟨_, _, _, step_core m n R P Γ loc hloc k y B A L hI K L' hK hL' hKL c hc keep
    (fun _ => hk1), ?_, ?_, ?_⟩
  · intro i hi; exact Function.update_of_ne (by omega) _ _
  · rw [Function.update_self, nb_ans]
    refine le_trans (Nat.mul_le_mul_left _ ?_) hsum
    refine le_trans (cP_mono _ (fun v => ∃ p ∈ A ×ˢ Finset.range K,
      hitT loc p.1 K L' (c p.1) p.2 v) bank ?_) (cP_union _ _ _)
    rintro v _ ⟨t', ht', w, hw1, hw2, he⟩
    obtain ⟨t, ht, i, hi, -, rfl⟩ := (mem_newA A K L' c keep t').mp ht'
    exact ⟨(t, i), Finset.mem_product.mpr ⟨ht, Finset.mem_range.mpr hi⟩, w, hw1, hw2, he⟩
  · calc K * A.card = (A ×ˢ Finset.range K).card := by
          rw [Finset.card_product, Finset.card_range, Nat.mul_comm]
      _ ≤ _ := newA_card_ge m n R P Γ k y B A L hI K L' hL' hKL c hc keep _ (fun p hp => by
          obtain ⟨a, b⟩ := Finset.mem_product.mp hp
          exact ⟨a, Finset.mem_range.mp b, trivial⟩)

theorem few2 (m n R e q : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z) (V : Finset (Nat × Nat)) (hG : GHyp m n R e q P Γ loc V)
    (k : Nat) (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat)
    (hI : Inv m n R P Γ k y B A L) (hk : k ≤ R)
    (hbl : ∑ i ∈ Finset.range k, nb (y i) ≤ e) (hL : 1 ≤ L) : A.card * L ≤ q := by
  by_contra hlt
  push_neg at hlt
  let ch0 : Z → Nat × Nat → Prop := fun _ u => u.1 < L ∧ u.2 < L ∧ u.1 + u.2 < L - 1
  have hch0 : ∀ t ∈ A, DnL L (ch0 t) := by
    intro t _
    refine ⟨fun u h => ⟨h.1, h.2.1⟩, fun u w h h1 h2 => ?_⟩
    obtain ⟨a1, a2, a3⟩ := h
    exact ⟨by omega, by omega, by omega⟩
  obtain ⟨hD0, hR0⟩ := hI.1 ch0 hch0
  obtain ⟨ys, _, hL0⟩ := ext_truth R e P (Γ (Wd B A ch0)) (R - k) k y (by omega) hR0 hbl
  have hsum := hG.2.2.1 ys _ hD0 hL0
  let S : Finset Z := (Finset.range R).biUnion (fun i => (P (hst ys i)).toFinset.image loc)
  have hS : S.card ≤ q := by
    refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum (fun i _ => ?_)) hsum)
    exact le_trans Finset.card_image_le (List.toFinset_card_le _)
  let anch : Finset Z := (A ×ˢ Finset.range L).image (fun p => cellA p.1 (p.2, L - 1 - p.2))
  have hcard : anch.card = A.card * L := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    intro p hp p' hp' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hp'
    simp only at h
    have ht := hI.2.1 p.1 hp.1 p'.1 hp'.1 (p.2, L - 1 - p.2) (p'.2, L - 1 - p'.2)
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) h
    rw [ht] at h
    have hu := cellA_inj _ _ _ h
    have := congrArg Prod.fst hu
    simp only at this
    exact Prod.ext ht this
  obtain ⟨z, hzA, hzS⟩ : ∃ z ∈ anch, z ∉ S := by
    by_contra h
    push_neg at h
    have : anch.card ≤ S.card := Finset.card_le_card (fun x hx => h x hx)
    omega
  obtain ⟨⟨t, a⟩, hp, rfl⟩ := Finset.mem_image.mp hzA
  simp only [Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨htA, ha⟩ := hp
  let ch1 : Z → Nat × Nat → Prop := fun t' u => ch0 t' u ∨ (t' = t ∧ u = (a, L - 1 - a))
  have hch1 : ∀ t' ∈ A, DnL L (ch1 t') := by
    intro t' ht'
    refine ⟨?_, ?_⟩
    · rintro u (h | ⟨_, rfl⟩)
      · exact ⟨h.1, h.2.1⟩
      · simp; omega
    · rintro u w (h | ⟨h1, rfl⟩) hu1 hu2
      · exact Or.inl ((hch0 t' ht').2 u _ h hu1 hu2)
      · by_cases hu : u = (a, L - 1 - a)
        · exact Or.inr ⟨h1, hu⟩
        · left
          have : u.1 ≠ a ∨ u.2 ≠ L - 1 - a := by
            by_contra hh
            push_neg at hh
            exact hu (Prod.ext hh.1 hh.2)
          simp only at hu1 hu2
          exact ⟨by omega, by omega, by omega⟩
  obtain ⟨hD1, -⟩ := hI.1 ch1 hch1
  have hBt := hI.2.2 t htA (a, L - 1 - a) (by simp; omega) (by simp; omega)
  have key : ∀ x, x ≠ cellA t (a, L - 1 - a) → (Wd B A ch1 x ↔ Wd B A ch0 x) := by
    intro x hx
    constructor
    · rintro (h | ⟨t', ht', u, h1 | ⟨h2, h3⟩, h4⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t', ht', u, h1, h4⟩
      · exfalso; apply hx; rw [h4, h2, h3]
    · rintro (h | ⟨t', ht', u, h1, h4⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t', ht', u, Or.inl h1, h4⟩
  have h1t : Wd B A ch1 (cellA t (a, L - 1 - a)) := Or.inr ⟨t, htA, _, Or.inr ⟨rfl, rfl⟩, rfl⟩
  have h0t : ¬ Wd B A ch0 (cellA t (a, L - 1 - a)) := by
    rintro (h | ⟨t', ht', u, hu, h4⟩)
    · exact hBt.1 h
    · obtain ⟨u1, u2, u3⟩ := hu
      have e := hI.2.1 t htA t' ht' (a, L - 1 - a) u (by simp; omega) (by simp; omega) u1 u2 h4
      subst e
      have := cellA_inj _ _ _ h4
      rw [← this] at u3
      simp at u3
      omega
  have hL1 : Lgl R e P ys (Γ (Wd B A ch1)) := by
    refine lgl_transfer R e P ys _ _ 0 hL0 (fun i hi => absurd hi (Nat.not_lt_zero _)) ?_
    intro i _ hi v hv
    apply hG.1 v _ _ hD1 hD0
    apply key
    intro h
    apply hzS
    rw [← h]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
      Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, rfl⟩⟩
  obtain ⟨v, hvV, hv⟩ := hG.2.1 _ hBt.2
  exact hv _ _ hD1 hD0 h1t h0t (hG.2.2.2 ys _ _ hD1 hD0 hL1 hL0 v hvV)

theorem truth_phase (m n R e q : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z) (V : Finset (Nat × Nat)) (hG : GHyp m n R e q P Γ loc V) :
    ∀ s : Nat, ∀ (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat), s + 1 ≤ R →
      Inv m n R P Γ (R - (s+1)) y B A L →
      ∑ i ∈ Finset.range (R - (s+1)), nb (y i) ≤ e → 1 ≤ L →
      A.card^(2^(s+1) - 1) * L^(2^(s+1)) ≤ (128^s * q)^(2^(s+1) - 1) := by
  intro s
  induction s with
  | zero =>
    intro y B A L hR hI hbl hL
    have := last m n R e q P Γ loc V hG y B A L (by omega) hI hbl
    simp only [Nat.zero_add, pow_one, pow_zero, Nat.one_mul, Nat.add_one_sub_one]
    nlinarith
  | succ s ih =>
    intro y B A L hR hI hbl hL
    set k := R - (s+1+1) with hk
    set t := 2^(s+1) - 1 with ht
    have h2 : 2 ≤ 2^(s+1) := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^(s+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e1 : 2^(s+1+1) - 1 = 2*t+1 := by rw [pow_succ]; omega
    have e2 : 2^(s+1+1) = 2*t+2 := by rw [pow_succ]; omega
    have e3 : 2^(s+1) = t+1 := by omega
    rw [e1, e2, show (128:Nat)^(s+1) = 128 * 128^s by rw [pow_succ, Nat.mul_comm]]
    rcases Nat.eq_zero_or_pos A.card with hM0 | hM0
    · rw [hM0, zero_pow (by omega)]; simp
    have hMq := few m n R e q P Γ loc V hG k y B A L hI (by omega) hbl hL
    obtain ⟨K, hK2, hK1, hK8⟩ := pickK A.card q hM0 hMq
    by_cases hL2 : 2*K - 1 ≤ L
    · obtain ⟨hL'1, hL4⟩ := floor_le L K (by omega) hL2
      have hKL : (2*K-1) * (L / (2*K-1)) ≤ L := Nat.mul_div_le L (2*K-1)
      obtain ⟨y', B', A', hI', hy', hnb, hcnt⟩ := step_truth m n R P Γ loc hG.1 k y B A L hI K
        (L / (2*K-1)) (by omega) hL'1 hKL
      have hbank := bank_le m n R e q P Γ loc V hG k y B A L hI (by omega) hbl
      have hI2 : Inv m n R P Γ (R - (s+1)) y' B' A' (L / (2*K-1)) := by
        rw [show R - (s+1) = k + 1 by omega]; exact hI'
      have hbl2 : ∑ i ∈ Finset.range (R - (s+1)), nb (y' i) ≤ e := by
        rw [show R - (s+1) = k + 1 by omega, Finset.sum_range_succ, hnb, Nat.add_zero]
        rw [Finset.sum_congr rfl (fun i hi => by rw [hy' i (Finset.mem_range.mp hi)])]
        exact hbl
      have hih := ih y' B' A' (L / (2*K-1)) (by omega) hI2 hbl2 hL'1
      have hM : K * A.card ≤ 2 * A'.card := by
        have : K * (K * A.card) ≤ K * (2 * A'.card) := by nlinarith
        exact Nat.le_of_mul_le_mul_left this (by omega)
      rw [e3] at hih
      exact ar_truth A.card L A'.card (L / (2*K-1)) K q (128^s) t (by omega)
        (Nat.one_le_pow _ _ (by norm_num)) hM hL4 hK8 hih
    · have hLK : L < 2*K := by omega
      have hLL : L*L ≤ 4*K*K := by nlinarith
      have hML : A.card * L * L ≤ 32 * q := by nlinarith
      exact ar_truth_deg A.card L q (128^s) t (Nat.one_le_pow _ _ (by norm_num)) hMq hML

theorem blank_phase (m n R e q : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z) (V : Finset (Nat × Nat)) (hG : GHyp m n R e q P Γ loc V)
    (j : Nat) (hjR : j < R) (he1 : 1 ≤ e) (heq : e < q) (t : Nat) (ht : t + 1 = 2^(R-j)) :
    ∀ i', i' ≤ j → ∀ (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat),
      Inv m n R P Γ (j - i') y B A L →
      (∑ i ∈ Finset.range (j - i'), nb (y i)) * j ≤ (j - i') * e → 1 ≤ L →
      A.card^t * L^(t+1) * e^i' ≤ ((16*R)^i' * 128^(R-j-1) * q)^(t + i') := by
  intro i'
  induction i' with
  | zero =>
    intro _ y B A L hI hbl hL
    have hbl' : ∑ i ∈ Finset.range (R - (R-j-1+1)), nb (y i) ≤ e := by
      rw [show R - (R-j-1+1) = j by omega]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · rw [hj]; simp
      · simp only [Nat.sub_zero] at hbl
        exact Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm j e] at hbl; exact hbl) hj
    have hI' : Inv m n R P Γ (R - (R-j-1+1)) y B A L := by
      rw [show R - (R-j-1+1) = j by omega]; simpa using hI
    have := truth_phase m n R e q P Γ loc V hG (R-j-1) y B A L (by omega) hI' hbl' hL
    rw [show R-j-1+1 = R-j by omega, ← ht, Nat.add_sub_cancel] at this
    simpa using this
  | succ i ih =>
    intro hij y B A L hI hbl hL
    set k := j - (i+1) with hk
    have hj1 : 1 ≤ j := by omega
    have hblk : ∑ i ∈ Finset.range k, nb (y i) ≤ e := by
      have : (∑ i ∈ Finset.range k, nb (y i)) * j ≤ j * e :=
        le_trans hbl (Nat.mul_le_mul_right _ (by omega))
      exact Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm j e] at this; exact this) hj1
    obtain ⟨K, hK1, hKj, hKe⟩ := pickKb q j e he1 hj1 heq
    have hjq : (j+1)*q ≤ R*q := Nat.mul_le_mul_right _ (by omega)
    have hKR : K * e ≤ R * q := le_trans hKe hjq
    by_cases hL2 : 2*K - 1 ≤ L
    · obtain ⟨hL'1, hL4⟩ := floor_le L K hK1 hL2
      have hKL : (2*K-1) * (L / (2*K-1)) ≤ L := Nat.mul_div_le L (2*K-1)
      obtain ⟨y', B', A', hI', hy', hnb, hcard⟩ := step_blank m n R P Γ loc hG.1 k y B A L hI K
        (L / (2*K-1)) hK1 hL'1 hKL (by omega)
      have hbank := bank_le m n R e q P Γ loc V hG k y B A L hI (by omega) hblk
      have hnbj : nb (y' k) * j ≤ e := by
        have h1 : K * (nb (y' k) * j) ≤ K * e := by nlinarith
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hI2 : Inv m n R P Γ (j - i) y' B' A' (L / (2*K-1)) := by
        rw [show j - i = k + 1 by omega]; exact hI'
      have hbl2 : (∑ i ∈ Finset.range (j - i), nb (y' i)) * j ≤ (j - i) * e := by
        rw [show j - i = k + 1 by omega, Finset.sum_range_succ]
        rw [Finset.sum_congr rfl (fun i hi => by rw [hy' i (Finset.mem_range.mp hi)])]
        have : (∑ i ∈ Finset.range k, nb (y i)) * j ≤ k * e := by simpa [hk] using hbl
        nlinarith
      have hih := ih (by omega) y' B' A' (L / (2*K-1)) hI2 hbl2 hL'1
      have := ar_blank A.card L A'.card (L / (2*K-1)) K q e
        ((16*R)^i * 128^(R-j-1)) R t i (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by norm_num))))
        (by omega) hcard hL4 hKR hih
      have e5 : 16*R*((16*R)^i * 128^(R-j-1)) = (16*R)^(i+1) * 128^(R-j-1) := by ring
      rw [e5] at this
      exact this
    · have hLK : L ≤ 2*K - 2 := by omega
      have hLe : L * e ≤ 2 * R * q := by
        have h1 : L * e ≤ (2*K) * e := Nat.mul_le_mul_right _ (by omega)
        calc L * e ≤ (2*K)*e := h1
          _ = 2 * (K*e) := by ring
          _ ≤ 2 * (R*q) := Nat.mul_le_mul_left _ hKR
          _ = 2*R*q := by ring
      have hML : A.card * L ≤ 1 * q := by
        rw [Nat.one_mul]
        exact few2 m n R e q P Γ loc V hG k y B A L hI (by omega) hblk hL
      have := ar_blank_deg A.card L q e 1 R t i le_rfl (by omega) hML hLe (by omega)
      refine le_trans this (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ?_) _)
      have h16 : 2 * R ≤ (16*R)^(i+1) := by
        calc 2 * R ≤ 16 * R := by omega
          _ = (16*R)^1 := (pow_one _).symm
          _ ≤ (16*R)^(i+1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h128 : 1 ≤ 128^(R-j-1) := Nat.one_le_pow _ _ (by norm_num)
      nlinarith

def A0 (m : Nat) : Finset Z := (Finset.range m).image (fun k => ((k, 0, 0) : Z))

theorem A0_card (m : Nat) : (A0 m).card = m := by
  unfold A0
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]

theorem inv0 (m n R : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (y : Nat → Yl) : Inv m n R P Γ 0 y (fun _ => False) (A0 m) n := by
  have memA : ∀ t, t ∈ A0 m ↔ t.1 < m ∧ t.2.1 = 0 ∧ t.2.2 = 0 := by
    intro t
    unfold A0
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨hk, rfl, rfl⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨t.1, h1, by ext <;> simp [h2, h3]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ch hch
    refine ⟨⟨?_, ?_⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · rintro z (h | ⟨t, ht, u, hu, rfl⟩)
      · exact h.elim
      · have := (memA t).mp ht
        have hb := (hch t ht).1 u hu
        simp only [cellA, Dm]
        omega
    · rintro z w (h | ⟨t, ht, u, hu, rfl⟩) h1 h2 h3
      · exact h.elim
      · have := (memA t).mp ht
        simp only [cellA] at h1 h2 h3
        right
        refine ⟨t, ht, (z.2.1, z.2.2), (hch t ht).2 _ u hu (by simp; omega) (by simp; omega), ?_⟩
        simp only [cellA]
        ext <;> simp <;> omega
  · intro t ht t' ht' u u' _ _ _ _ h
    have a := (memA t).mp ht
    have b := (memA t').mp ht'
    simp only [cellA, Prod.mk.injEq] at h
    ext <;> omega
  · intro t ht u h1 h2
    have := (memA t).mp ht
    refine ⟨fun h => h, ?_⟩
    simp only [cellA, Dm]
    omega

theorem bank_cum (m n R e q : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z) (V : Finset (Nat × Nat)) (hG : GHyp m n R e q P Γ loc V)
    (k : Nat) (y : Nat → Yl) (B : Z → Prop) (A : Finset Z) (L : Nat)
    (hI : Inv m n R P Γ k y B A L) (hk : k < R)
    (hbl : ∑ i ∈ Finset.range k, nb (y i) ≤ e) :
    ∑ i ∈ Finset.range (k+1), (P (hst y i)).length ≤ q := by
  obtain ⟨hD0, hR0⟩ := hI.1 (fun _ _ => False) (fun t _ => ch0_dn L)
  obtain ⟨ys, hys, hL0⟩ := ext_truth R e P _ (R - k) k y (by omega) hR0 hbl
  have hsum := hG.2.2.1 ys _ hD0 hL0
  calc ∑ i ∈ Finset.range (k+1), (P (hst y i)).length
      = ∑ i ∈ Finset.range (k+1), (P (hst ys i)).length := Finset.sum_congr rfl (fun i hi => by
          rw [hst_congr y ys i (fun j hj => (hys j (by
            have := Finset.mem_range.mp hi; omega)).symm)])
    _ ≤ ∑ i ∈ Finset.range R, (P (hst ys i)).length :=
        Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
    _ ≤ q := hsum

theorem blank_all (m n R e q : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z) (V : Finset (Nat × Nat)) (hG : GHyp m n R e q P Γ loc V)
    (hqe : q ≤ e) (hn : 1 ≤ n) :
    ∀ k, k + 1 ≤ R → ∃ (y : Nat → Yl) (B : Z → Prop) (A : Finset Z),
      Inv m n R P Γ k y B A n ∧ m ≤ A.card ∧
      ∑ i ∈ Finset.range k, nb (y i) ≤ ∑ i ∈ Finset.range k, (P (hst y i)).length ∧
      ∑ i ∈ Finset.range k, (P (hst y i)).length ≤ q := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ => [], _, _, inv0 m n R P Γ _, (A0_card m).ge, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨y, B, A, hI, hA, h1, h2⟩ := ih (by omega)
    have hcum := bank_cum m n R e q P Γ loc V hG k y B A n hI (by omega) (by omega)
    obtain ⟨y', B', A', hI', hy', hnb, hcard⟩ := step_blank m n R P Γ loc hG.1 k y B A n hI 1
      n le_rfl hn (by simp) (by omega)
    have hh : ∀ i ≤ k, hst y' i = hst y i := fun i hi =>
      hst_congr _ _ _ (fun j hj => hy' j (by omega))
    have s1 : ∑ i ∈ Finset.range (k+1), nb (y' i) = ∑ i ∈ Finset.range k, nb (y i) + nb (y' k) := by
      rw [Finset.sum_range_succ, Finset.sum_congr rfl (fun i hi => by rw [hy' i (Finset.mem_range.mp hi)])]
    have s2 : ∑ i ∈ Finset.range (k+1), (P (hst y' i)).length =
        ∑ i ∈ Finset.range (k+1), (P (hst y i)).length :=
      Finset.sum_congr rfl (fun i hi => by rw [hh i (by have := Finset.mem_range.mp hi; omega)])
    refine ⟨y', B', A', hI', by omega, ?_, ?_⟩
    · rw [s1, s2, Finset.sum_range_succ]
      omega
    · rw [s2]; exact hcum

theorem test_triv (m n e Q j d : Nat) (hd : 2 ≤ d) (hn : 1 ≤ n) (hQ : m*n^2 ≤ Q) :
    m^(d-1) * n^d * (min e (m*n^2))^j ≤ Q^(d+j-1) := by
  have h1 : n^d ≤ (n^2)^(d-1) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hn (by omega)
  have h2 : (min e (m*n^2))^j ≤ (m*n^2)^j := Nat.pow_le_pow_left (min_le_right _ _) _
  calc m^(d-1) * n^d * (min e (m*n^2))^j ≤ m^(d-1) * (n^2)^(d-1) * (m*n^2)^j :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = (m*n^2)^(d-1+j) := by rw [pow_add]; ring
    _ ≤ Q^(d-1+j) := Nat.pow_le_pow_left hQ _
    _ = Q^(d+j-1) := by rw [show d-1+j = d+j-1 by omega]

theorem main_lb (m n R e q : Nat) (P : List Yl → List (Nat × Nat)) (Γ : (Z → Prop) → Cl)
    (loc : Nat × Nat → Z) (V : Finset (Nat × Nat)) (hG : GHyp m n R e q P Γ loc V)
    (hR : 2 ≤ R) (hn : 1 ≤ n) (j : Nat) (hj : j < R) :
    m^(2^(R-j)-1) * n^(2^(R-j)) * (min e (m*n^2))^j ≤
      ((128*(R+1))^R * q)^(2^(R-j) + j - 1) := by
  have hd2 : 2 ≤ 2^(R-j) := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^(R-j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC1 : 1 ≤ (128*(R+1))^R := Nat.one_le_pow _ _ (by omega)
  have hqQ : q ≤ (128*(R+1))^R * q := Nat.le_mul_of_pos_left _ hC1
  by_cases hbig : m*n^2 ≤ q
  · exact test_triv m n e _ j _ hd2 hn (le_trans hbig hqQ)
  push_neg at hbig
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    have hI : Inv m n R P Γ (R - (R-1+1)) (fun _ => []) (fun _ => False) (A0 m) n := by
      rw [show R - (R-1+1) = 0 by omega]; exact inv0 m n R P Γ _
    have := truth_phase m n R e q P Γ loc V hG (R-1) _ _ _ n (by omega) hI
      (by rw [show R - (R-1+1) = 0 by omega]; simp) hn
    rw [A0_card, show R-1+1 = R by omega] at this
    simp only [Nat.sub_zero, pow_zero, Nat.mul_one, Nat.add_zero]
    refine le_trans this (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ?_) _)
    calc 128^(R-1) ≤ 128^R := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 128^R * (R+1)^R := Nat.le_mul_of_pos_right _ (by positivity)
      _ = (128*(R+1))^R := (mul_pow _ _ _).symm
  by_cases hqe : q ≤ e
  · exfalso
    obtain ⟨y, B, A, hI, hA, h1, h2⟩ := blank_all m n R e q P Γ loc V hG hqe hn (R-1) (by omega)
    have := last m n R e q P Γ loc V hG y B A n (by omega) hI (by omega)
    have : m*n^2 ≤ q := by
      rw [pow_two]; exact le_trans (Nat.mul_le_mul_right _ hA) this
    omega
  push_neg at hqe
  rcases Nat.eq_zero_or_pos e with he0 | he1
  · simp [he0, zero_pow (Nat.pos_iff_ne_zero.mp hj0)]
  have hmin : min e (m*n^2) = e := min_eq_left (by omega)
  obtain ⟨t, ht1⟩ : ∃ t, t + 1 = 2^(R-j) := ⟨2^(R-j) - 1, by omega⟩
  rw [hmin, ← ht1, show t + 1 - 1 = t by omega, show t + 1 + j - 1 = t + j by omega]
  have := blank_phase m n R e q P Γ loc V hG j hj he1 hqe t ht1 j le_rfl (fun _ => [])
    (fun _ => False) (A0 m) n (by rw [Nat.sub_self]; exact inv0 m n R P Γ _)
    (by rw [Nat.sub_self]; simp) hn
  rw [A0_card] at this
  refine le_trans this (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ?_) _)
  calc (16*R)^j * 128^(R-j-1) ≤ (128*(R+1))^j * (128*(R+1))^(R-j-1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          (Nat.pow_le_pow_left (by omega) _)
    _ = (128*(R+1))^(j + (R-j-1)) := (pow_add _ _ _).symm
    _ ≤ (128*(R+1))^R := Nat.pow_le_pow_right (by omega) (by omega)

def legalS (R e : Nat) (P : List Yl → List (Nat × Nat)) (y : Nat → Yl) (c : Cl) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (∀ i : Fin R,
     let bank := P (List.ofFn (fun j : Fin i.val => y j.val))
     let word := bank.map (fun v => c v.1 v.2)
     let z := y i.val
     z.length = bank.length ∧
       ∀ pair ∈ z.zip word, pair.1 = some pair.2 ∨ (i.val+1 < R ∧ pair.1 = none)) ∧
  (∑ i : Fin R, ((y i.val).filter (fun x => decide (x = none))).length) ≤ e

theorem nb_eq' (z : Yl) (inst : ∀ x : Option (Fin 3), Decidable (x = none)) :
    (z.filter (fun x => @decide (x = none) (inst x))).length = nb z := by
  unfold nb; congr 1; apply List.filter_congr; intro x _; exact decide_eq_decide.mpr Iff.rfl

theorem lgl_iff (R e : Nat) (P : List Yl → List (Nat × Nat)) (y : Nat → Yl) (c : Cl) :
    legalS R e P y c ↔ Lgl R e P y c := by
  have hs : (∑ i ∈ Finset.range R, nb (y i)) =
      ∑ i : Fin R, nb (y i.val) := (Fin.sum_univ_eq_sum_range (fun i => nb (y i)) R).symm
  unfold legalS Lgl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => h1 ⟨i, hi⟩, ?_⟩
    rw [hs]
    convert h2 using 3
    exact (nb_eq' _ _).symm
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => h1 i.val i.isLt, ?_⟩
    rw [hs] at h2
    convert h2 using 3
    exact nb_eq' _ _

open Classical in
noncomputable def GamF (site : Z → Nat × Nat) (a full : Cl) (D : Z → Prop) : Cl :=
  fun x y => if ∃ z, D z ∧ site z = (x, y) then full x y else a x y

open Classical in
noncomputable def locF (m n : Nat) (site : Z → Nat × Nat) (v : Nat × Nat) : Z :=
  if h : ∃ z, Dm m n z ∧ site z = v then Classical.choose h else (m, 0, 0)

theorem locF_iff (m n : Nat) (site : Z → Nat × Nat)
    (hsiteInj : ∀ z z', Dm m n z → Dm m n z' → site z = site z' → z = z')
    (D : Z → Prop) (hD : IsDn m n D) (v : Nat × Nat) :
    (∃ z, D z ∧ site z = v) ↔ D (locF m n site v) := by
  unfold locF
  constructor
  · rintro ⟨z, hz, hs⟩
    have h : ∃ z, Dm m n z ∧ site z = v := ⟨z, hD.1 z hz, hs⟩
    rw [dif_pos h]
    have hc := Classical.choose_spec h
    have : Classical.choose h = z := hsiteInj _ _ hc.1 (hD.1 z hz) (by rw [hc.2, hs])
    rw [this]; exact hz
  · intro hz
    by_cases h : ∃ z, Dm m n z ∧ site z = v
    · rw [dif_pos h] at hz
      exact ⟨_, hz, (Classical.choose_spec h).2⟩
    · rw [dif_neg h] at hz
      have := (hD.1 _ hz).1
      simp at this

theorem lb_bridge (m n R e q : Nat) (hR : 2 ≤ R) (hn : 1 ≤ n) (V J : Finset (Nat × Nat))
    (a full : Cl) (fits : Cl → Prop) (site : Z → Nat × Nat)
    (hsiteJ : ∀ z, Dm m n z → site z ∈ J)
    (hsiteInj : ∀ z z', Dm m n z → Dm m n z' → site z = site z' → z = z')
    (hJV : J ⊆ V) (hne : ∀ v ∈ J, a v.1 v.2 ≠ full v.1 v.2)
    (hfit : ∀ D, IsDn m n D → fits (GamF site a full D))
    (P : List Yl → List (Nat × Nat))
    (hcount : ∀ (c : Cl) (y : Nat → Yl), fits c → legalS R e P y c →
      (∑ i : Fin R, (P (List.ofFn (fun j : Fin i.val => y j.val))).length) ≤ q)
    (hid : ∀ (c l : Cl) (y : Nat → Yl), fits c → fits l → legalS R e P y c →
      legalS R e P y l → ∀ v ∈ V, c v.1 v.2 = l v.1 v.2) :
    ∀ j : Nat, j < R → m^(2^(R-j)-1) * n^(2^(R-j)) * (min e (m*n^2))^j ≤
      ((128*(R+1))^R * q)^(2^(R-j) + j - 1) := by
  intro j hj
  have hG : GHyp m n R e q P (GamF site a full) (locF m n site) V := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v D D' hD hD' hiff
      unfold GamF
      have e1 := locF_iff m n site hsiteInj D hD v
      have e2 := locF_iff m n site hsiteInj D' hD' v
      simp only [Prod.mk.eta]
      by_cases h : D (locF m n site v)
      · rw [if_pos (e1.mpr h), if_pos (e2.mpr (hiff.mp h))]
      · rw [if_neg (fun h' => h (e1.mp h')), if_neg (fun h' => h (hiff.mpr (e2.mp h')))]
    · intro z hz
      refine ⟨site z, hJV (hsiteJ z hz), ?_⟩
      intro D D' hD hD' h1 h2
      unfold GamF
      simp only [Prod.mk.eta]
      rw [if_pos ⟨z, h1, rfl⟩, if_neg]
      · exact (hne _ (hsiteJ z hz)).symm
      · rintro ⟨z', hz', hs⟩
        exact h2 (by rw [← hsiteInj _ _ (hD'.1 z' hz') hz hs]; exact hz')
    · intro y D hD hL
      have := hcount _ y (hfit D hD) ((lgl_iff R e P y _).mpr hL)
      rw [Fin.sum_univ_eq_sum_range (fun i => (P (List.ofFn (fun j : Fin i => y j.val))).length) R]
        at this
      exact this
    · intro y D D' hD hD' h1 h2
      exact hid _ _ y (hfit D hD) (hfit D' hD') ((lgl_iff R e P y _).mpr h1)
        ((lgl_iff R e P y _).mpr h2)
  exact main_lb m n R e q P _ _ V hG hR hn j hj

theorem lb_bridge2 (m n R e q : Nat) (hR : 2 ≤ R) (hn : 1 ≤ n) (V : Finset (Nat × Nat))
    (fits : Cl → Prop) (Γ : (Z → Prop) → Cl) (loc : Nat × Nat → Z)
    (hloc : ∀ v D D', IsDn m n D → IsDn m n D' → (D (loc v) ↔ D' (loc v)) →
      Γ D v.1 v.2 = Γ D' v.1 v.2)
    (hsep : ∀ z, Dm m n z → ∃ v ∈ V, ∀ D D', IsDn m n D → IsDn m n D' → D z → ¬ D' z →
      Γ D v.1 v.2 ≠ Γ D' v.1 v.2)
    (hfit : ∀ D, IsDn m n D → fits (Γ D))
    (P : List Yl → List (Nat × Nat))
    (hcount : ∀ (c : Cl) (y : Nat → Yl), fits c → legalS R e P y c →
      (∑ i : Fin R, (P (List.ofFn (fun j : Fin i.val => y j.val))).length) ≤ q)
    (hid : ∀ (c l : Cl) (y : Nat → Yl), fits c → fits l → legalS R e P y c →
      legalS R e P y l → ∀ v ∈ V, c v.1 v.2 = l v.1 v.2) :
    ∀ j : Nat, j < R → m^(2^(R-j)-1) * n^(2^(R-j)) * (min e (m*n^2))^j ≤
      ((128*(R+1))^R * q)^(2^(R-j) + j - 1) := by
  intro j hj
  have hG : GHyp m n R e q P Γ loc V := by
    refine ⟨hloc, hsep, ?_, ?_⟩
    · intro y D hD hL
      have := hcount _ y (hfit D hD) ((lgl_iff R e P y _).mpr hL)
      rw [Fin.sum_univ_eq_sum_range (fun i => (P (List.ofFn (fun j : Fin i => y j.val))).length) R]
        at this
      exact this
    · intro y D D' hD hD' h1 h2
      exact hid _ _ y (hfit D hD) (hfit D' hD') ((lgl_iff R e P y _).mpr h1)
        ((lgl_iff R e P y _).mpr h2)
  exact main_lb m n R e q P Γ loc V hG hR hn j hj

theorem count_lower (s b : Nat) (hs : 2 ≤ s) (hb : 0 < b)
    (hGdep : ∀ (D D' : Nat × Nat × Nat → Prop) (x y : Nat),
      (D (lc s b (x, y)) ↔ D' (lc s b (x, y))) → Gam s b D x y = Gam s b D' x y)
    (hGoff : ∀ D : Nat × Nat × Nat → Prop, Off s b (Gam s b D))
    (hGprp : ∀ D : Nat × Nat × Nat → Prop, Dn D → Prp s b (Gam s b D))
    (hemb : ∀ k i j : Nat, k < (s-1)^2 → i ≤ b → j ≤ b →
      inJ s b (ex s b k i) (ey s b k j) ∧ lc s b (ex s b k i, ey s b k j) = (k, i, j))
    (hsepA : ∀ (D D' : Nat × Nat × Nat → Prop) (k i j : Nat), k < (s-1)^2 → i ≤ b → j ≤ b →
      D (k, i, j) → ¬ D' (k, i, j) →
      Gam s b D (ex s b k i) (ey s b k j) ≠ Gam s b D' (ex s b k i) (ey s b k j))
    (hnb : ∀ x : Nat, x % (b+3) ≤ b →
      (¬ (x ≤ b ∨ s*(b+3) ≤ x) ↔ (1 ≤ x / (b+3) ∧ x / (b+3) < s))) :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let p := b+3
  let D := s*p+b
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
    (fun v => band v.1 ∨ band v.2)
  let proper := fun (f : C) => ∀ v ∈ V,
    ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
  let agree := fun (U : Finset (Nat × Nat)) (f g : C) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
  let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
  let n := b+1
  let m := (s-1)^2
  let a : C := aC s b
  let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
  let X := Nat × Nat
  let Y := List (Option (Fin 3))
  let hist := fun (y : Nat → Y) (i : Nat) => List.ofFn (fun j : Fin i => y j.val)
  ∀ R e : Nat, 2 ≤ R →
    let legal := fun (P : List Y → List X) (y : Nat → Y) (c : C) =>
      (∀ i : Fin R,
        let bank := P (hist y i.val)
        let word := bank.map (fun v => c v.1 v.2)
        let z := y i.val
        z.length = bank.length ∧
          ∀ pair ∈ z.zip word, pair.1 = some pair.2 ∨ (i.val+1 < R ∧ pair.1 = none)) ∧
      (∑ i : Fin R, ((y i.val).filter (fun x => decide (x = none))).length) ≤ e
    let works := fun (q : Nat) => ∃ P : List Y → List X,
      (∀ past, ∀ v ∈ P past, v ∈ J) ∧
      (∀ (c : C) (y : Nat → Y), fits c → legal P y c →
        (∑ i : Fin R, (P (hist y i.val)).length) ≤ q) ∧
      ∀ (c l : C) (y : Nat → Y), fits c → fits l → legal P y c → legal P y l → agree V c l
    let test := fun (q : Nat) => ∀ j : Nat, j < R →
      let d : Nat := 2^(R-j)
      m^(d-1) * n^d * (min e (m*n^2))^j ≤ q^(d+j-1)
    ∀ q : Nat, works q → test ((128*(R+1))^R*q) := by
  intro p D C band border V proper agree J n m a fits X Y hist R e hR legal works test q hw
  obtain ⟨P, -, hcount, hid⟩ := hw
  have hV : ∀ v : Nat × Nat, v ∈ V ↔ inV s b v.1 v.2 := by
    intro v
    simp only [V, band, D, p, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    unfold inV
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
  have hJ : ∀ v : Nat × Nat, v ∈ J ↔ inJ s b v.1 v.2 := by
    intro v
    simp only [J, Finset.mem_filter]
    rw [hV v]
    simp only [band, border, p]
    constructor
    · rintro ⟨_, h3, h4, h5, h6⟩
      have a1 := (hnb v.1 h3).1 h5
      have a2 := (hnb v.2 h4).1 h6
      exact ⟨h3, h4, a1.1, a1.2, a2.1, a2.2⟩
    · intro h
      unfold inJ at h
      have c1 := (Nat.div_lt_iff_lt_mul (show 0 < b+3 by omega)).1 h.2.2.2.1
      have c2 := (Nat.div_lt_iff_lt_mul (show 0 < b+3 by omega)).1 h.2.2.2.2.2
      refine ⟨⟨by omega, by omega, Or.inl h.1⟩, h.1, h.2.1,
        (hnb v.1 h.1).2 ⟨h.2.2.1, h.2.2.2.1⟩, (hnb v.2 h.2.1).2 ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
  have hprop : ∀ f : C, proper f ↔ Prp s b f := by
    intro f
    constructor
    · intro h x y hxy
      have := h (x, y) ((hV (x, y)).2 hxy)
      exact ⟨fun h1 => this.1 ((hV (x+1, y)).2 h1), fun h2 => this.2 ((hV (x, y+1)).2 h2)⟩
    · intro h v hv
      have := h v.1 v.2 ((hV v).1 hv)
      exact ⟨fun h1 => this.1 ((hV (v.1+1, v.2)).1 h1), fun h2 => this.2 ((hV (v.1, v.2+1)).1 h2)⟩
  have ofOff : ∀ f : C, Prp s b f → Off s b f → fits f := by
    intro f hP hO
    refine ⟨(hprop f).2 hP, ?_⟩
    intro v hv
    let _i : ∀ P : Prop, Decidable P := Classical.propDecidable
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    exact hO v.1 v.2 ((hV v).1 h1) (fun h' => h2 ((hJ v).2 h'))
  intro j hj
  refine lb_bridge2 ((s-1)^2) (b+1) R e q hR (by omega) V fits (Gam s b) (lc s b) ?_ ?_ ?_ P
    hcount hid j hj
  · intro v D D' _ _ h
    exact hGdep D D' v.1 v.2 (by rw [Prod.mk.eta]; exact h)
  · rintro ⟨k, i, jj⟩ ⟨hk, hi, hjj⟩
    simp only at hk hi hjj
    obtain ⟨hJe, -⟩ := hemb k i jj hk (by omega) (by omega)
    let _i : ∀ P : Prop, Decidable P := Classical.propDecidable
    refine ⟨(ex s b k i, ey s b k jj), Finset.mem_of_mem_filter _
      ((hJ (ex s b k i, ey s b k jj)).2 hJe), ?_⟩
    intro D D' _ _ h1 h2
    exact hsepA D D' k i jj hk (by omega) (by omega) h1 h2
  · intro D hD
    refine ofOff _ (hGprp D ?_) (hGoff D)
    intro k x y x' y' h hx hy
    exact hD.2 (k, x', y') (k, x, y) h rfl hx hy

open Classical in
theorem ub_diag (m N : Nat) (g : Nat → Nat → Nat → Prop)
    (hg : ∀ j a b a' b', a ≤ a' → b ≤ b' → g j a' b' → g j a b) :
    ((Finset.range m ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
      (fun (p : Nat × Nat × Nat) => ¬ g p.1 p.2.1 p.2.2 ∧ (p.2.1 = 0 ∨ p.2.2 = 0 ∨ g p.1 (p.2.1-1) (p.2.2-1)))).card
      ≤ m * (2*N-1) := by
  classical
  have hcard : (Finset.range m ×ˢ Finset.range (2*N-1)).card = m * (2*N-1) := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun (p : Nat × Nat × Nat) => (p.1, p.2.1 + (N - 1 - p.2.2)))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hp
    exact ⟨h1, by omega⟩
  · intro p hp p' hp' he
    obtain ⟨j, a, b⟩ := p
    obtain ⟨j', a', b'⟩ := p'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hp'
    simp only [Prod.mk.injEq] at he ⊢
    obtain ⟨⟨_, _, hb⟩, hn, hu⟩ := hp
    obtain ⟨⟨_, _, hb'⟩, hn', hu'⟩ := hp'
    obtain ⟨rfl, hd⟩ := he
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy a a' with h | h | h
    · exfalso
      rcases hu' with h0 | h0 | h0
      · omega
      · omega
      · exact hn (hg j a b (a'-1) (b'-1) (by omega) (by omega) h0)
    · subst h
      exact ⟨rfl, by omega⟩
    · exfalso
      rcases hu with h0 | h0 | h0
      · omega
      · omega
      · exact hn' (hg j a' b' (a-1) (b-1) (by omega) (by omega) h0)

open Classical in
theorem ub_diag_blank (m N : Nat) (g kin kout : Nat → Nat → Nat → Prop)
    (hg : ∀ j a b a' b', a ≤ a' → b ≤ b' → g j a' b' → g j a b)
    (hin : ∀ j a b, kin j a b → g j a b) (hout : ∀ j a b, kout j a b → ¬ g j a b) :
    ((Finset.range m ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
      (fun (p : Nat × Nat × Nat) => ¬ kin p.1 p.2.1 p.2.2 ∧
        (p.2.1 = 0 ∨ p.2.2 = 0 ∨ ¬ kout p.1 (p.2.1-1) (p.2.2-1)))).card
      ≤ m * (2*N-1) + 2 * ((Finset.range m ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
      (fun (p : Nat × Nat × Nat) => ¬ kin p.1 p.2.1 p.2.2 ∧ ¬ kout p.1 p.2.1 p.2.2)).card := by
  classical
  have hTc := ub_diag m N g hg
  have hZ2c : ((Finset.range m ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
      (fun (p : Nat × Nat × Nat) => p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧
        ¬ kin p.1 (p.2.1-1) (p.2.2-1) ∧ ¬ kout p.1 (p.2.1-1) (p.2.2-1))).card ≤
      ((Finset.range m ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
      (fun (p : Nat × Nat × Nat) => ¬ kin p.1 p.2.1 p.2.2 ∧ ¬ kout p.1 p.2.1 p.2.2)).card := by
    apply Finset.card_le_card_of_injOn (fun (p : Nat × Nat × Nat) => (p.1, p.2.1 - 1, p.2.2 - 1))
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        at hp ⊢
      obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := hp
      exact ⟨⟨h1, by omega, by omega⟩, h6, h7⟩
    · intro p hp p' hp' he
      obtain ⟨j, a, b⟩ := p
      obtain ⟨j', a', b'⟩ := p'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        at hp hp'
      simp only [Prod.mk.injEq] at he ⊢
      obtain ⟨_, h4, h5, _⟩ := hp
      obtain ⟨_, h4', h5', _⟩ := hp'
      obtain ⟨h6, h7, h8⟩ := he
      exact ⟨h6, by omega, by omega⟩
  have hsub : (Finset.range m ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
      (fun (p : Nat × Nat × Nat) => ¬ kin p.1 p.2.1 p.2.2 ∧
        (p.2.1 = 0 ∨ p.2.2 = 0 ∨ ¬ kout p.1 (p.2.1-1) (p.2.2-1))) ⊆
      ((Finset.range m ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
      (fun (p : Nat × Nat × Nat) => ¬ g p.1 p.2.1 p.2.2 ∧ (p.2.1 = 0 ∨ p.2.2 = 0 ∨ g p.1 (p.2.1-1) (p.2.2-1))) ∪
      (Finset.range m ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
      (fun (p : Nat × Nat × Nat) => ¬ kin p.1 p.2.1 p.2.2 ∧ ¬ kout p.1 p.2.1 p.2.2)) ∪
      (Finset.range m ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
      (fun (p : Nat × Nat × Nat) => p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧
        ¬ kin p.1 (p.2.1-1) (p.2.2-1) ∧ ¬ kout p.1 (p.2.1-1) (p.2.2-1)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpS, hk, hu⟩ := hp
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    by_cases hgp : g p.1 p.2.1 p.2.2
    · exact Or.inl (Or.inr ⟨hpS, hk, fun h => hout _ _ _ h hgp⟩)
    · rcases hu with h0 | h0 | h0
      · exact Or.inl (Or.inl ⟨hpS, hgp, Or.inl h0⟩)
      · exact Or.inl (Or.inl ⟨hpS, hgp, Or.inr (Or.inl h0)⟩)
      · by_cases h1 : p.2.1 = 0
        · exact Or.inl (Or.inl ⟨hpS, hgp, Or.inl h1⟩)
        by_cases h2 : p.2.2 = 0
        · exact Or.inl (Or.inl ⟨hpS, hgp, Or.inr (Or.inl h2)⟩)
        by_cases hg1 : g p.1 (p.2.1-1) (p.2.2-1)
        · exact Or.inl (Or.inl ⟨hpS, hgp, Or.inr (Or.inr hg1)⟩)
        · exact Or.inr ⟨hpS, h1, h2, fun h => hg1 (hin _ _ _ h), h0⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans (Finset.card_union_le _ _) ?_
  have hu2 := Finset.card_union_le
    ((Finset.range m ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
      (fun (p : Nat × Nat × Nat) => ¬ g p.1 p.2.1 p.2.2 ∧ (p.2.1 = 0 ∨ p.2.2 = 0 ∨ g p.1 (p.2.1-1) (p.2.2-1))))
    ((Finset.range m ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
      (fun (p : Nat × Nat × Nat) => ¬ kin p.1 p.2.1 p.2.2 ∧ ¬ kout p.1 p.2.1 p.2.2))
  generalize m * (2*N-1) = K at hTc ⊢
  omega

theorem ub_lattice (m n x' r : Nat) (hr : 0 < r) (U : Finset (Nat × Nat × Nat)) :
    ((Finset.range m ×ˢ (Finset.range n ×ˢ Finset.range n)).filter
      (fun (p : Nat × Nat × Nat) => (p.1, p.2.1/(x'*r), p.2.2/(x'*r)) ∈ U ∧ p.2.1 % x' = x'-1 ∧
        p.2.2 % x' = x'-1)).card ≤ U.card * (r*r) := by
  classical
  have hcard : (U ×ˢ (Finset.range r ×ˢ Finset.range r)).card = U.card * (r*r) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_range]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn
    (fun (p : Nat × Nat × Nat) => ((p.1, p.2.1/(x'*r), p.2.2/(x'*r)), (p.2.1/x' % r, p.2.2/x' % r)))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨_, hU, _, _⟩ := hp
    exact ⟨hU, Nat.mod_lt _ hr, Nat.mod_lt _ hr⟩
  · intro p hp p' hp' he
    obtain ⟨j, u, v⟩ := p
    obtain ⟨j', u', v'⟩ := p'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hp'
    simp only [Prod.mk.injEq] at he ⊢
    obtain ⟨_, _, hu, hv⟩ := hp
    obtain ⟨_, _, hu', hv'⟩ := hp'
    obtain ⟨⟨hj, hA, hB⟩, hC, hD⟩ := he
    have key : ∀ w w' : Nat, w / (x'*r) = w' / (x'*r) → w / x' % r = w' / x' % r →
        w % x' = w' % x' → w = w' := by
      intro w w' h1 h2 h3
      have e1 := Nat.div_add_mod (w/x') r
      have e1' := Nat.div_add_mod (w'/x') r
      rw [Nat.div_div_eq_div_mul] at e1 e1'
      rw [h1, h2] at e1
      have h4 : w / x' = w' / x' := e1.symm.trans e1'
      have e2 := Nat.div_add_mod w x'
      have e2' := Nat.div_add_mod w' x'
      rw [h4, h3] at e2
      exact e2.symm.trans e2'
    exact ⟨hj, key u u' hA hC (hu.trans hu'.symm), key v v' hB hD (hv.trans hv'.symm)⟩

theorem ub_tiles_scale (n x : Nat) (hn : 1 ≤ n) (hx : 1 ≤ x) (hx2 : x ≤ 2*n) :
    (2*((n+x-1)/x) - 1) * x ≤ 3*n := by
  have h1 := Nat.div_mul_le_self (n+x-1) x
  have e : (2*((n+x-1)/x) - 1) * x = 2*((n+x-1)/x * x) - x := by
    rw [Nat.sub_mul, one_mul, mul_assoc]
  rw [e]
  rcases Nat.lt_or_ge n x with h | h
  · have hN1 : (n+x-1)/x ≤ 1 := by
      have := (Nat.div_lt_iff_lt_mul hx).2 (show n+x-1 < 2*x by omega)
      omega
    have := Nat.mul_le_mul_right x hN1
    omega
  · omega

theorem ub_cornerfacts (n x u : Nat) (hx : 0 < x) (hu : u < n) :
    u ≤ (u/x)*x + x - 1 ∧ (1 ≤ u/x → (u/x - 1)*x + x - 1 ≤ u) ∧ u/x < (n+x-1)/x := by
  have hN : u / x < (n+x-1)/x := by
    rw [show n + x - 1 = n - 1 + x by omega, Nat.add_div_right _ hx]
    have : u / x ≤ (n-1)/x := by
      gcongr
      omega
    omega
  have e1 := Nat.div_add_mod u x
  have e2 := Nat.mod_lt u hx
  refine ⟨?_, ?_, hN⟩
  · generalize u / x = A at e1 ⊢
    generalize u % x = B at e1 e2
    have : x * A = A * x := Nat.mul_comm _ _
    omega
  · intro hA
    generalize u / x = A at e1 hA ⊢
    generalize u % x = B at e1 e2
    obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    have : x * (A'+1) = A' * x + x := by ring
    rw [Nat.add_sub_cancel]
    omega

open Classical in
theorem ub_round (m n x' r : Nat) (hx' : 0 < x') (hr : 0 < r)
    (g Kin Kout : Nat → Nat → Nat → Prop)
    (hg : ∀ j a b a' b', a ≤ a' → b ≤ b' → g j a' b' → g j a b)
    (hin : ∀ j a b, Kin j a b → g j a b) (hout : ∀ j a b, Kout j a b → ¬ g j a b)
    (hKin : ∀ j a b a' b', a ≤ a' → b ≤ b' → Kin j a' b' → Kin j a b)
    (hKout : ∀ j a b a' b', a ≤ a' → b ≤ b' → Kout j a b → Kout j a' b') :
    ((Finset.range m ×ˢ (Finset.range n ×ˢ Finset.range n)).filter
      (fun (p : Nat × Nat × Nat) => p.2.1 % x' = x'-1 ∧ p.2.2 % x' = x'-1 ∧
        ¬ Kin p.1 p.2.1 p.2.2 ∧ ¬ Kout p.1 p.2.1 p.2.2)).card ≤
    (m * (2*((n+x'*r-1)/(x'*r)) - 1) + 2 *
      ((Finset.range m ×ˢ (Finset.range ((n+x'*r-1)/(x'*r)) ×ˢ
          Finset.range ((n+x'*r-1)/(x'*r)))).filter
        (fun (t : Nat × Nat × Nat) => ¬ Kin t.1 (t.2.1*(x'*r)+(x'*r)-1) (t.2.2*(x'*r)+(x'*r)-1) ∧
          ¬ Kout t.1 (t.2.1*(x'*r)+(x'*r)-1) (t.2.2*(x'*r)+(x'*r)-1))).card) * (r*r) := by
  classical
  have hx : 0 < x'*r := Nat.mul_pos hx' hr
  have hmono : ∀ a a', a ≤ a' → a*(x'*r)+(x'*r)-1 ≤ a'*(x'*r)+(x'*r)-1 := by
    intro a a' h
    have := Nat.mul_le_mul_right (x'*r) h
    omega
  have hU := ub_diag_blank m ((n+x'*r-1)/(x'*r))
    (fun j a b => g j (a*(x'*r)+(x'*r)-1) (b*(x'*r)+(x'*r)-1))
    (fun j a b => Kin j (a*(x'*r)+(x'*r)-1) (b*(x'*r)+(x'*r)-1))
    (fun j a b => Kout j (a*(x'*r)+(x'*r)-1) (b*(x'*r)+(x'*r)-1))
    (fun j a b a' b' ha hb h => hg j _ _ _ _ (hmono a a' ha) (hmono b b' hb) h)
    (fun j a b h => hin j _ _ h) (fun j a b h => hout j _ _ h)
  refine le_trans ?_ (Nat.mul_le_mul_right (r*r) hU)
  refine le_trans ?_ (ub_lattice m n x' r hr _)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨j, u, v⟩ := p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  obtain ⟨⟨hj, hu, hv⟩, hlu, hlv, hki, hko⟩ := hp
  obtain ⟨cu1, cu2, cu3⟩ := ub_cornerfacts n (x'*r) u hx hu
  obtain ⟨cv1, cv2, cv3⟩ := ub_cornerfacts n (x'*r) v hx hv
  refine ⟨⟨hj, hu, hv⟩, ⟨⟨hj, cu3, cv3⟩, ?_, ?_⟩, hlu, hlv⟩
  · intro h
    exact hki (hKin j _ _ _ _ cu1 cv1 h)
  · by_cases ha : u / (x'*r) = 0
    · exact Or.inl ha
    by_cases hb : v / (x'*r) = 0
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ?_)
    intro h
    exact hko (hKout j _ _ _ _ (cu2 (Nat.pos_of_ne_zero ha)) (cv2 (Nat.pos_of_ne_zero hb)) h)

theorem ub_choose (T B k0 : Nat) (hTB : T ≤ B) :
    ∃ k, k ≤ k0 ∧ T * 4^(k0-k) ≤ B ∧ (k = 0 ∨ B * 4^k < 4 * T * 4^k0) := by
  classical
  have hex : ∃ k, T * 4^(k0-k) ≤ B ∧ k ≤ k0 :=
    ⟨k0, by rw [Nat.sub_self, pow_zero, mul_one]; exact hTB, le_refl _⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).2, (Nat.find_spec hex).1, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · left; exact h
  · right
    have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hk := (Nat.find_spec hex).2
    generalize Nat.find hex = k at h hmin hk
    have h1 : B < T * 4^(k0 - (k-1)) := by
      by_contra hc
      exact hmin ⟨not_lt.mp hc, by omega⟩
    have e : k0 - (k-1) = (k0 - k) + 1 := by omega
    rw [e, pow_succ] at h1
    have e2 : 4^k0 = 4^(k0-k) * 4^k := by rw [← pow_add]; congr 1; omega
    rw [e2]
    have hpos : 0 < 4^k := by positivity
    nlinarith

theorem ub_invT (A B E x0 xi xs D j : Nat) (hD : 1 ≤ D)
    (hI : xi^D * B^(D-1+j) ≤ A^(D-1) * x0 * E^j)
    (hs : B*xs^2 ≤ A*xi) :
    xs^(2*D) * B^(2*D-1+j) ≤ A^(2*D-1) * x0 * E^j := by
  have h1 : (B*xs^2)^D ≤ (A*xi)^D := Nat.pow_le_pow_left hs D
  have e1 : xs^(2*D) * B^(2*D-1+j) = (B*xs^2)^D * B^(D-1+j) := by
    rw [mul_pow, ← pow_mul, show 2*D-1+j = D + (D-1+j) by omega, pow_add,
      show 2*D = 2*D from rfl]
    ring
  have e2 : A^(2*D-1) * x0 * E^j = A^D * (A^(D-1) * x0 * E^j) := by
    rw [show 2*D-1 = D + (D-1) by omega, pow_add]; ring
  rw [e1, e2]
  calc (B*xs^2)^D * B^(D-1+j) ≤ (A*xi)^D * B^(D-1+j) := Nat.mul_le_mul_right _ h1
    _ = A^D * (xi^D * B^(D-1+j)) := by rw [mul_pow]; ring
    _ ≤ A^D * (A^(D-1) * x0 * E^j) := Nat.mul_le_mul_left _ hI

theorem ub_invK (A B E x0 xi xs D j : Nat) (hD : 2 ≤ D) (hB : 0 < B) (hEB : E ≤ B)
    (hI : xi^D * B^(D-1+j) ≤ A^(D-1) * x0 * E^j)
    (hs : B*xs^2 ≤ E*xi^2) :
    xs^D * B^(D-1+(j+1)) ≤ A^(D-1) * x0 * E^(j+1) := by
  have hle : xs ≤ xi := by
    have h3 : B*xs^2 ≤ B*xi^2 := le_trans hs (Nat.mul_le_mul_right _ hEB)
    have h4 : xs^2 ≤ xi^2 := Nat.le_of_mul_le_mul_left h3 hB
    by_contra hc
    have : xi^2 < xs^2 := Nat.pow_lt_pow_left (not_le.mp hc) (by norm_num)
    omega
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 2 := ⟨D-2, by omega⟩
  have h2 : xs^(k+2) * B ≤ E * xi^(k+2) := by
    calc xs^(k+2) * B = (B*xs^2) * xs^k := by ring
      _ ≤ (E*xi^2) * xi^k := Nat.mul_le_mul hs (Nat.pow_le_pow_left hle _)
      _ = E * xi^(k+2) := by ring
  calc xs^(k+2) * B^(k+2-1+(j+1)) = (xs^(k+2) * B) * B^(k+2-1+j) := by
        rw [show k+2-1+(j+1) = (k+2-1+j)+1 by omega, pow_succ]; ring
    _ ≤ (E * xi^(k+2)) * B^(k+2-1+j) := Nat.mul_le_mul_right _ h2
    _ = E * (xi^(k+2) * B^(k+2-1+j)) := by ring
    _ ≤ E * (A^(k+2-1) * x0 * E^j) := Nat.mul_le_mul_left _ hI
    _ = A^(k+2-1) * x0 * E^(j+1) := by ring

theorem ub_finT (m n q E x x0 k j : Nat) (hq : 0 < q) (hx0 : x0 ≤ 2*n)
    (hI : x^(k+1) * (16*q)^(k+j) ≤ (24*m*n)^k * x0 * (16*E)^j)
    (htest : m^(2*k+1) * n^(2*k+2) * E^j ≤ q^(2*k+1+j)) : 3*m*n*x ≤ 8*q := by
  have hK : 0 < (16*q)^(k+j) := by positivity
  have hc : 3^(k+1) * 24^k * 2 * 16^j ≤ 8^(k+1) * 16^k * 16^j := by
    have h72 : (3*24)^k ≤ (8*16)^k := Nat.pow_le_pow_left (by norm_num) k
    simp only [mul_pow] at h72
    calc 3^(k+1) * 24^k * 2 * 16^j = 6 * (3^k * 24^k) * 16^j := by ring
      _ ≤ 8 * (8^k * 16^k) * 16^j := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) h72)
      _ = 8^(k+1) * 16^k * 16^j := by ring
  have hmain : (3*m*n*x)^(k+1) * (16*q)^(k+j) ≤ (8*q)^(k+1) * (16*q)^(k+j) := by
    calc (3*m*n*x)^(k+1) * (16*q)^(k+j) = (3*m*n)^(k+1) * (x^(k+1) * (16*q)^(k+j)) := by
          rw [mul_pow]; ring
      _ ≤ (3*m*n)^(k+1) * ((24*m*n)^k * x0 * (16*E)^j) := Nat.mul_le_mul_left _ hI
      _ ≤ (3*m*n)^(k+1) * ((24*m*n)^k * (2*n) * (16*E)^j) := by gcongr
      _ = (3^(k+1) * 24^k * 2 * 16^j) * (m^(2*k+1) * n^(2*k+2) * E^j) := by ring
      _ ≤ (3^(k+1) * 24^k * 2 * 16^j) * q^(2*k+1+j) := Nat.mul_le_mul_left _ htest
      _ ≤ (8^(k+1) * 16^k * 16^j) * q^(2*k+1+j) := Nat.mul_le_mul_right _ hc
      _ = (8*q)^(k+1) * (16*q)^(k+j) := by ring
  have h2 := Nat.le_of_mul_le_mul_right hmain hK
  by_contra hc2
  have := Nat.pow_lt_pow_left (not_le.mp hc2) (by omega : k + 1 ≠ 0)
  omega

theorem ub_finK (m n q E x x0 h j β : Nat) (hq : 0 < q) (hx0 : x0 ≤ 2*n) (hEq : E ≤ q)
    (hβ : β ≤ E)
    (hI : x^(2*h+2) * (16*q)^(2*h+1+j) ≤ (24*m*n)^(2*h+1) * x0 * (16*E)^j)
    (htest : m^(2*h+1) * n^(2*h+2) * E^(j+1) ≤ q^(2*h+2+j)) : β*x^2 ≤ 4*q := by
  suffices hE : E*x^2 ≤ 4*q from le_trans (Nat.mul_le_mul_right _ hβ) hE
  have hK : 0 < (16*q)^(2*h+1+j) := by positivity
  have hEh : E^h ≤ q^h := Nat.pow_le_pow_left hEq h
  have hc : 24^(2*h+1) * 2 * 16^j ≤ 4^(h+1) * 16^(2*h+1) * 16^j := by
    have h1 : (24*24)^h ≤ (4*16*16)^h := Nat.pow_le_pow_left (by norm_num) h
    simp only [mul_pow] at h1
    calc 24^(2*h+1) * 2 * 16^j = 48 * (24^h * 24^h) * 16^j := by ring
      _ ≤ 64 * (4^h * 16^h * 16^h) * 16^j :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) h1)
      _ = 4^(h+1) * 16^(2*h+1) * 16^j := by ring
  have hmain : (E*x^2)^(h+1) * (16*q)^(2*h+1+j) ≤ (4*q)^(h+1) * (16*q)^(2*h+1+j) := by
    calc (E*x^2)^(h+1) * (16*q)^(2*h+1+j)
          = E^h * (E * (x^(2*h+2) * (16*q)^(2*h+1+j))) := by ring
      _ ≤ q^h * (E * ((24*m*n)^(2*h+1) * x0 * (16*E)^j)) :=
          Nat.mul_le_mul hEh (Nat.mul_le_mul_left _ hI)
      _ ≤ q^h * (E * ((24*m*n)^(2*h+1) * (2*n) * (16*E)^j)) := by gcongr
      _ = (24^(2*h+1) * 2 * 16^j) * q^h * (m^(2*h+1) * n^(2*h+2) * E^(j+1)) := by ring
      _ ≤ (24^(2*h+1) * 2 * 16^j) * q^h * q^(2*h+2+j) := Nat.mul_le_mul_left _ htest
      _ ≤ (4^(h+1) * 16^(2*h+1) * 16^j) * q^h * q^(2*h+2+j) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ = (4*q)^(h+1) * (16*q)^(2*h+1+j) := by ring
  have h2 := Nat.le_of_mul_le_mul_right hmain hK
  by_contra hc2
  have := Nat.pow_lt_pow_left (not_le.mp hc2) (by omega : h + 1 ≠ 0)
  omega

theorem ub_testD (m n q E R t j D : Nat)
    (test : ∀ j : Nat, j < R → m^(2^(R-j)-1) * n^(2^(R-j)) * E^j ≤ q^(2^(R-j)+j-1))
    (hj : j < R) (ht : R - j = t) (hD : 2^t = D) : m^(D-1) * n^D * E^j ≤ q^(D+j-1) := by
  have h := test j hj
  rw [ht, hD] at h
  exact h

theorem ub_arith (m n q E R : Nat) (x β : Nat → Nat) (hR : 2 ≤ R) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (test : ∀ j : Nat, j < R → m^(2^(R-j)-1) * n^(2^(R-j)) * E^j ≤ q^(2^(R-j)+j-1))
    (hE : E ≤ m*n^2) (hβ : ∀ i, β i ≤ E) (hβ0 : β 0 = 0)
    (hx0 : x 0 ≤ 2*n) (hxpos : ∀ i, 1 ≤ x i)
    (step : ∀ i, i + 1 < R → x (i+1) = 1 ∨ 16*q*x (i+1)^2 ≤ 4*(3*m*n*x i + 2*β i * x i^2)) :
    3*m*n*x (R-1) + 2*β (R-1) * x (R-1)^2 ≤ 16*q := by
  have h4R : 4 ≤ 2^R := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^R := Nat.pow_le_pow_right (by norm_num) hR
  have hmnq : m*n ≤ q := by
    have t0 := ub_testD m n q E R R 0 (2^R) test (by omega) (by omega) rfl
    rw [pow_zero, mul_one, Nat.add_zero] at t0
    have h1 : (m*n)^(2^R-1) ≤ q^(2^R-1) := by
      calc (m*n)^(2^R-1) = m^(2^R-1) * n^(2^R-1) := mul_pow _ _ _
        _ ≤ m^(2^R-1) * n^(2^R) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))
        _ ≤ q^(2^R-1) := t0
    by_contra hc
    have := Nat.pow_lt_pow_left (not_le.mp hc) (show 2^R-1 ≠ 0 by omega)
    omega
  have hq : 0 < q := by
    have : 0 < m*n := Nat.mul_pos hm hn
    omega
  have hEq : E ≤ q := by
    have t1 := ub_testD m n q E R 1 (R-1) 2 test (by omega) (by omega) (by norm_num)
    rw [show 2+(R-1)-1 = R by omega, show (2:Nat)-1 = 1 from rfl, pow_one] at t1
    have h1 : E^R ≤ q^R := by
      calc E^R = E * E^(R-1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ (m*n^2) * E^(R-1) := Nat.mul_le_mul_right _ hE
        _ ≤ q^R := t1
    by_contra hc
    have := Nat.pow_lt_pow_left (not_le.mp hc) (show R ≠ 0 by omega)
    omega
  have inv : ∀ i, 1 ≤ i → i < R → (x i = 1 ∨ ∃ t j, 1 ≤ t ∧ t + j = i ∧
      x i^(2^t) * (16*q)^(2^t-1+j) ≤ (24*m*n)^(2^t-1) * x 0 * (16*E)^j) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      have h0 := step 0 (by omega)
      simp only [Nat.zero_add] at h0
      rcases h0 with h | h
      · left; exact h
      · right
        refine ⟨1, 0, le_refl _, rfl, ?_⟩
        rw [hβ0] at h
        calc x 1^(2^1) * (16*q)^(2^1-1+0) = x 1^2 * (16*q) := by norm_num
          _ ≤ 24*m*n*x 0 := by nlinarith [Nat.zero_le (m*n*x 0)]
          _ = (24*m*n)^(2^1-1) * x 0 * (16*E)^0 := by norm_num
    | succ i hi ih =>
      intro hiR
      have ih' := ih (by omega)
      rcases step i (by omega) with h | h
      · left; exact h
      have key : 16*q*x (i+1)^2 ≤ 24*m*n*x i ∨ 16*q*x (i+1)^2 ≤ 16*E*x i^2 := by
        have h1 : β i * x i^2 ≤ E * x i^2 := Nat.mul_le_mul_right _ (hβ i)
        rcases le_total (3*m*n*x i) (2*β i*x i^2) with h2 | h2
        · right; nlinarith
        · left; nlinarith
      rcases ih' with h1 | ⟨t, j, ht, htj, hI⟩
      · left
        rw [h1] at key
        have hle : x (i+1) ≤ 1 := by
          by_contra hc
          have h2 : 2 ≤ x (i+1) := by omega
          have h3 : 4 ≤ x (i+1)^2 := by nlinarith
          have h4 : 16*q*4 ≤ 16*q*x (i+1)^2 := Nat.mul_le_mul_left _ h3
          rcases key with k | k <;> nlinarith [hβ i]
        have := hxpos (i+1)
        omega
      · right
        rcases key with k | k
        · refine ⟨t+1, j, by omega, by omega, ?_⟩
          have e : 2^(t+1) = 2*2^t := by rw [pow_succ]; ring
          rw [e]
          exact ub_invT (24*m*n) (16*q) (16*E) (x 0) (x i) (x (i+1)) (2^t) j
            (Nat.two_pow_pos t) hI k
        · refine ⟨t, j+1, ht, by omega, ?_⟩
          have hD : 2 ≤ 2^t := by
            calc 2 = 2^1 := by norm_num
              _ ≤ 2^t := Nat.pow_le_pow_right (by norm_num) ht
          exact ub_invK (24*m*n) (16*q) (16*E) (x 0) (x i) (x (i+1)) (2^t) j hD
            (by omega) (by omega) hI k
  have hfin := inv (R-1) (by omega) (by omega)
  rcases hfin with h1 | ⟨t, j, ht, htj, hI⟩
  · rw [h1]
    nlinarith [hβ (R-1)]
  · have g1 : 3*m*n*x (R-1) ≤ 8*q := by
      obtain ⟨k, hk⟩ : ∃ k, 2^t = k+1 := ⟨2^t - 1, by have := Nat.two_pow_pos t; omega⟩
      have hI' : x (R-1)^(k+1) * (16*q)^(k+j) ≤ (24*m*n)^k * x 0 * (16*E)^j := by
        rw [hk, show k+1-1+j = k+j by omega, show k+1-1 = k by omega] at hI
        exact hI
      have tt := ub_testD m n q E R (t+1) j (2*k+2) test (by omega) (by omega)
        (by rw [pow_succ, hk]; ring)
      rw [show 2*k+2-1 = 2*k+1 by omega, show 2*k+2+j-1 = 2*k+1+j by omega] at tt
      exact ub_finT m n q E (x (R-1)) (x 0) k j hq hx0 hI' tt
    have g2 : 2*β (R-1) * x (R-1)^2 ≤ 8*q := by
      obtain ⟨h, hh⟩ : ∃ h, 2^t = 2*h+2 := ⟨2^(t-1) - 1, by
        have e : 2^t = 2*2^(t-1) := by rw [← pow_succ']; congr 1; omega
        have := Nat.two_pow_pos (t-1)
        omega⟩
      have hI' : x (R-1)^(2*h+2) * (16*q)^(2*h+1+j) ≤ (24*m*n)^(2*h+1) * x 0 * (16*E)^j := by
        rw [hh, show 2*h+2-1+j = 2*h+1+j by omega, show 2*h+2-1 = 2*h+1 by omega] at hI
        exact hI
      have tt := ub_testD m n q E R t (j+1) (2*h+2) test (by omega) (by omega) hh
      rw [show 2*h+2-1 = 2*h+1 by omega, show 2*h+2+(j+1)-1 = 2*h+2+j by omega] at tt
      have := ub_finK m n q E (x (R-1)) (x 0) h j (β (R-1)) hq hx0 hEq (hβ (R-1)) hI' tt
      linarith
    linarith

theorem ub_Tx (m n Z β x : Nat) (hn : 1 ≤ n) (hx : 1 ≤ x) (hx2 : x ≤ 2*n) (hZ : Z ≤ β) :
    (m*(2*((n+x-1)/x)-1) + 2*Z) * (x*x) ≤ 3*m*n*x + 2*β*x^2 := by
  have hts := ub_tiles_scale n x hn hx hx2
  have h1 : m*(2*((n+x-1)/x)-1)*(x*x) ≤ 3*m*n*x := by
    calc m*(2*((n+x-1)/x)-1)*(x*x) = m*x*((2*((n+x-1)/x)-1)*x) := by ring
      _ ≤ m*x*(3*n) := Nat.mul_le_mul_left _ hts
      _ = 3*m*n*x := by ring
  have h2 : 2*Z*(x*x) ≤ 2*β*x^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hZ)
  rw [add_mul]
  omega

theorem ub_account (m n q E R : Nat) (k Z β c : Nat → Nat) (hR : 2 ≤ R) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (test : ∀ j : Nat, j < R → m^(2^(R-j)-1) * n^(2^(R-j)) * E^j ≤ q^(2^(R-j)+j-1))
    (hE : E ≤ m*n^2) (hβ : ∀ i, β i ≤ E) (hβ0 : β 0 = 0) (hZ : ∀ i, Z i ≤ β i)
    (hk0 : 2^(k 0) ≤ 2*n)
    (hmono : ∀ i, i + 1 < R → k (i+1) ≤ k i)
    (hch : ∀ i, i + 1 < R → k (i+1) = 0 ∨
      16*q*4^(k (i+1)) < 4*(m*(2*((n+2^(k i)-1)/2^(k i))-1) + 2*Z i)*4^(k i))
    (hc : ∀ i, i + 1 < R → c i ≤ 16*q)
    (hlast : c (R-1) ≤ (m*(2*((n+2^(k (R-1))-1)/2^(k (R-1)))-1) + 2*Z (R-1)) * 4^(k (R-1))) :
    ∑ i ∈ Finset.range R, c i ≤ 16*R*q := by
  have hk : ∀ i, i < R → k i ≤ k 0 := by
    intro i
    induction i with
    | zero => intro _; exact le_refl _
    | succ i ih => intro hi; exact le_trans (hmono i (by omega)) (ih (by omega))
  have hx2 : ∀ i, i < R → 2^(k i) ≤ 2*n := fun i hi =>
    le_trans (Nat.pow_le_pow_right (by norm_num) (hk i hi)) hk0
  have e4 : ∀ t : Nat, (4:Nat)^t = 2^t * 2^t := fun t => by rw [← mul_pow]; norm_num
  have key := ub_arith m n q E R (fun i => 2^(k i)) β hR hm hn test hE hβ hβ0 hk0
    (fun i => Nat.one_le_two_pow) (by
      intro i hi
      rcases hch i hi with h | h
      · left
        show 2^(k (i+1)) = 1
        rw [h, pow_zero]
      · right
        show 16*q*(2^(k (i+1)))^2 ≤ 4*(3*m*n*2^(k i) + 2*β i*(2^(k i))^2)
        have hT := ub_Tx m n (Z i) (β i) (2^(k i)) hn Nat.one_le_two_pow (hx2 i (by omega)) (hZ i)
        rw [e4, e4] at h
        nlinarith [hT, h])
  have hfin : c (R-1) ≤ 16*q := by
    have hT := ub_Tx m n (Z (R-1)) (β (R-1)) (2^(k (R-1))) hn Nat.one_le_two_pow
      (hx2 (R-1) (by omega)) (hZ (R-1))
    rw [e4] at hlast
    have key' : 3*m*n*2^(k (R-1)) + 2*β (R-1)*(2^(k (R-1)))^2 ≤ 16*q := key
    nlinarith [hT, hlast, key']
  have hall : ∀ i ∈ Finset.range R, c i ≤ 16*q := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h : i + 1 < R
    · exact hc i h
    · have : i = R - 1 := by omega
      rw [this]
      exact hfin
  calc ∑ i ∈ Finset.range R, c i ≤ ∑ i ∈ Finset.range R, 16*q := Finset.sum_le_sum hall
    _ = 16*R*q := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

theorem ub_blank_count {α β : Type} [DecidableEq α] : ∀ (L : List α) (z : List (Option β))
    (S : Finset α), L.Nodup → z.length = L.length → S ⊆ L.toFinset →
    (∀ p ∈ S, ∀ pr ∈ z.zip L, pr.2 = p → pr.1 = none) →
    S.card ≤ (z.filter (fun x => @decide (x = none) (Classical.propDecidable _))).length := by
  intro L
  induction L with
  | nil =>
    intro z S _ _ hS _
    have : S = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      have := hS hp
      simp at this
    rw [this, Finset.card_empty]
    exact Nat.zero_le _
  | cons a L ih =>
    intro z S hnd hlen hS hz
    cases z with
    | nil => simp at hlen
    | cons o z =>
      have hnd' : L.Nodup := (List.nodup_cons.1 hnd).2
      have haL : a ∉ L := (List.nodup_cons.1 hnd).1
      have hlen' : z.length = L.length := by simpa using hlen
      have hz' : ∀ p ∈ S, ∀ pr ∈ z.zip L, pr.2 = p → pr.1 = none := by
        intro p hp pr hpr h
        exact hz p hp pr (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hpr) h
      have hfl : (z.filter (fun x => @decide (x = none) (Classical.propDecidable _))).length ≤
          ((o :: z).filter (fun x => @decide (x = none) (Classical.propDecidable _))).length := by
        rw [List.filter_cons]
        split_ifs
        · simp
        · exact le_refl _
      by_cases ha : a ∈ S
      · have ho : o = none := hz a ha (o, a) (by rw [List.zip_cons_cons]; exact List.mem_cons_self) rfl
        have hsub : S.erase a ⊆ L.toFinset := by
          intro p hp
          have hpa := Finset.ne_of_mem_erase hp
          have hpS := hS (Finset.mem_of_mem_erase hp)
          rw [List.toFinset_cons, Finset.mem_insert] at hpS
          rcases hpS with h | h
          · exact absurd h hpa
          · exact h
        have h1 := ih z (S.erase a) hnd' hlen' hsub
          (fun p hp pr hpr h => hz' p (Finset.mem_of_mem_erase hp) pr hpr h)
        have h2 := Finset.card_erase_add_one ha
        have h3 : ((o :: z).filter (fun x => @decide (x = none) (Classical.propDecidable _))).length =
            (z.filter (fun x => @decide (x = none) (Classical.propDecidable _))).length + 1 := by
          rw [List.filter_cons]
          split_ifs with hd
          · rw [List.length_cons]
          · exact (hd (@decide_eq_true _ (Classical.propDecidable _) ho)).elim
        omega
      · have hsub : S ⊆ L.toFinset := by
          intro p hp
          have hpS := hS hp
          rw [List.toFinset_cons, Finset.mem_insert] at hpS
          rcases hpS with h | h
          · exact absurd (h ▸ hp) ha
          · exact h
        exact le_trans (ih z S hnd' hlen' hsub hz') hfl

abbrev UPt := Nat × Nat × Nat

def kIn (K : List (UPt × Option Bool)) (j a b : Nat) : Prop :=
  ∃ u : UPt, (u, some true) ∈ K ∧ u.1 = j ∧ a ≤ u.2.1 ∧ b ≤ u.2.2

def kOut (n : Nat) (K : List (UPt × Option Bool)) (j a b : Nat) : Prop :=
  n ≤ a ∨ n ≤ b ∨ ∃ u : UPt, (u, some false) ∈ K ∧ u.1 = j ∧ u.2.1 ≤ a ∧ u.2.2 ≤ b

open Classical in
noncomputable def unres (m n : Nat) (K : List (UPt × Option Bool)) (x' : Nat) : Finset UPt :=
  (Finset.range m ×ˢ (Finset.range n ×ˢ Finset.range n)).filter
    (fun (p : Nat × Nat × Nat) => p.2.1 % x' = x'-1 ∧ p.2.2 % x' = x'-1 ∧
        ¬ kIn K p.1 p.2.1 p.2.2 ∧ ¬ kOut n K p.1 p.2.1 p.2.2)

open Classical in
noncomputable def zc (m n : Nat) (K : List (UPt × Option Bool)) (x : Nat) : Nat :=
  ((Finset.range m ×ˢ (Finset.range ((n+x-1)/x) ×ˢ Finset.range ((n+x-1)/x))).filter
    (fun (t : Nat × Nat × Nat) => ¬ kIn K t.1 (t.2.1*x+x-1) (t.2.2*x+x-1) ∧
          ¬ kOut n K t.1 (t.2.1*x+x-1) (t.2.2*x+x-1))).card

noncomputable def tv (m n : Nat) (K : List (UPt × Option Bool)) (x : Nat) : Nat :=
  m*(2*((n+x-1)/x)-1) + 2*zc m n K x

noncomputable def chk (m n q : Nat) (K : List (UPt × Option Bool)) (k : Nat) : Nat :=
  if h : tv m n K (2^k) ≤ 16*q then Classical.choose (ub_choose (tv m n K (2^k)) (16*q) k h) else k

theorem chk_spec (m n q : Nat) (K : List (UPt × Option Bool)) (k : Nat) (h : tv m n K (2^k) ≤ 16*q) :
    chk m n q K k ≤ k ∧ tv m n K (2^k) * 4^(k - chk m n q K k) ≤ 16*q ∧
    (chk m n q K k = 0 ∨ 16*q * 4^(chk m n q K k) < 4 * tv m n K (2^k) * 4^k) := by
  unfold chk
  rw [dite_cond_eq_true (eq_true h)]
  exact Classical.choose_spec (ub_choose (tv m n K (2^k)) (16*q) k h)

abbrev USt := List (UPt × Option Bool) × Nat × Nat

noncomputable def kOf (R m n q : Nat) (st : USt) : Nat :=
  if st.2.2 + 1 < R then chk m n q st.1 st.2.1 else 0

noncomputable def bankOf (R m n q : Nat) (st : USt) : List UPt :=
  (unres m n st.1 (2^(kOf R m n q st))).toList

noncomputable def stepS {ρ : Type} (R m n q : Nat) (dec : UPt → ρ → Bool) (st : USt)
    (z : List (Option ρ)) : USt :=
  (st.1 ++ ((bankOf R m n q st).zip z).map (fun pr => (pr.1, pr.2.map (dec pr.1))),
    kOf R m n q st, st.2.2 + 1)

theorem k0_ex (n : Nat) : ∃ k, n < 2^k := ⟨n, Nat.lt_two_pow_self⟩

noncomputable def kz (n : Nat) : Nat := Nat.find (k0_ex n)

noncomputable def runS {ρ : Type} (R m n q : Nat) (dec : UPt → ρ → Bool)
    (h : List (List (Option ρ))) : USt :=
  h.foldl (stepS R m n q dec) ([], kz n, 0)

noncomputable def stratP {ρ : Type} (R m n q : Nat) (dec : UPt → ρ → Bool)
    (h : List (List (Option ρ))) : List UPt :=
  bankOf R m n q (runS R m n q dec h)

def uhst {ρ : Type} (y : Nat → List (Option ρ)) (i : Nat) : List (List (Option ρ)) :=
  List.ofFn (fun j : Fin i => y j.val)

theorem uhst_succ {ρ : Type} (y : Nat → List (Option ρ)) (i : Nat) :
    uhst y (i+1) = uhst y i ++ [y i] := by
  unfold uhst
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

theorem runS_succ {ρ : Type} (R m n q : Nat) (dec : UPt → ρ → Bool) (y : Nat → List (Option ρ))
    (i : Nat) : runS R m n q dec (uhst y (i+1)) =
      stepS R m n q dec (runS R m n q dec (uhst y i)) (y i) := by
  unfold runS
  rw [uhst_succ, List.foldl_append]
  rfl

theorem runS_zero {ρ : Type} (R m n q : Nat) (dec : UPt → ρ → Bool) (y : Nat → List (Option ρ)) :
    runS R m n q dec (uhst y 0) = ([], kz n, 0) := rfl

theorem runS_idx {ρ : Type} (R m n q : Nat) (dec : UPt → ρ → Bool) (y : Nat → List (Option ρ)) :
    ∀ i, (runS R m n q dec (uhst y i)).2.2 = i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [runS_succ]; unfold stepS; simp only; rw [ih]

theorem kz_spec (n : Nat) (hn : 1 ≤ n) : n < 2^(kz n) ∧ 2^(kz n) ≤ 2*n := by
  refine ⟨Nat.find_spec (k0_ex n), ?_⟩
  rcases Nat.eq_zero_or_pos (kz n) with h | h
  · rw [h]; omega
  · have hmin := Nat.find_min (k0_ex n) (show kz n - 1 < kz n by omega)
    have e : 2^(kz n) = 2 * 2^(kz n - 1) := by rw [← pow_succ']; congr 1; omega
    omega

theorem uzip_swap {α β γ : Type} (f : α → γ) : ∀ (L : List α) (z : List β) (p : α) (o : β),
    (p, o) ∈ L.zip z → (o, f p) ∈ z.zip (L.map f)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: L, b :: z, p, o, h => by
      rw [List.zip_cons_cons, List.mem_cons] at h
      rw [List.map_cons, List.zip_cons_cons, List.mem_cons]
      rcases h with h | h
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      · right
        exact uzip_swap f L z p o h

def ALeg {ρ : Type} (R e : Nat) (P : List (List (Option ρ)) → List UPt) (y : Nat → List (Option ρ))
    (col : UPt → ρ) : Prop :=
  (∀ i, i < R → (y i).length = (P (uhst y i)).length ∧
     ∀ pr ∈ (y i).zip ((P (uhst y i)).map col), pr.1 = some pr.2 ∨ (i+1 < R ∧ pr.1 = none)) ∧
  (∑ i ∈ Finset.range R,
    ((y i).filter (fun x => @decide (x = none) (Classical.propDecidable _))).length) ≤ e

def gT {ρ : Type} (m n : Nat) (dec : UPt → ρ → Bool) (col : UPt → ρ) (j a b : Nat) : Prop :=
  j < m ∧ a < n ∧ b < n ∧ dec (j,a,b) (col (j,a,b)) = true

def IdealC {ρ : Type} (m n : Nat) (dec : UPt → ρ → Bool) (col : UPt → ρ) : Prop :=
  ∀ j a b a' b', a ≤ a' → b ≤ b' → gT m n dec col j a' b' → gT m n dec col j a b

def Sound {ρ : Type} (m n : Nat) (dec : UPt → ρ → Bool) (col : UPt → ρ)
    (K : List (UPt × Option Bool)) : Prop :=
  ∀ u o, (u, some o) ∈ K → (u.1 < m ∧ u.2.1 < n ∧ u.2.2 < n) ∧ o = dec u (col u)

theorem kIn_sound {ρ : Type} (m n : Nat) (dec : UPt → ρ → Bool) (col : UPt → ρ)
    (K : List (UPt × Option Bool)) (hS : Sound m n dec col K) (hI : IdealC m n dec col) :
    ∀ j a b, kIn K j a b → gT m n dec col j a b := by
  rintro j a b ⟨u, hu, hj, ha, hb⟩
  obtain ⟨⟨h1, h2, h3⟩, ho⟩ := hS u true hu
  have hg : gT m n dec col u.1 u.2.1 u.2.2 := ⟨h1, h2, h3, ho.symm⟩
  subst hj
  exact hI _ _ _ _ _ ha hb hg

theorem kOut_sound {ρ : Type} (m n : Nat) (dec : UPt → ρ → Bool) (col : UPt → ρ)
    (K : List (UPt × Option Bool)) (hS : Sound m n dec col K) (hI : IdealC m n dec col) :
    ∀ j a b, kOut n K j a b → ¬ gT m n dec col j a b := by
  rintro j a b (h | h | ⟨u, hu, hj, ha, hb⟩) hg
  · exact absurd hg.2.1 (by omega)
  · exact absurd hg.2.2.1 (by omega)
  · obtain ⟨_, ho⟩ := hS u false hu
    subst hj
    have h4 := (hI _ _ _ _ _ ha hb hg).2.2.2
    have h5 : dec u (col u) = true := h4
    rw [h5] at ho
    exact absurd ho (by decide)

theorem kIn_mono (K : List (UPt × Option Bool)) :
    ∀ j a b a' b', a ≤ a' → b ≤ b' → kIn K j a' b' → kIn K j a b := by
  rintro j a b a' b' ha hb ⟨u, hu, hj, h1, h2⟩
  exact ⟨u, hu, hj, le_trans ha h1, le_trans hb h2⟩

theorem kOut_mono (n : Nat) (K : List (UPt × Option Bool)) :
    ∀ j a b a' b', a ≤ a' → b ≤ b' → kOut n K j a b → kOut n K j a' b' := by
  rintro j a b a' b' ha hb (h | h | ⟨u, hu, hj, h1, h2⟩)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr ⟨u, hu, hj, le_trans h1 ha, le_trans h2 hb⟩)

theorem kIn_app (K L : List (UPt × Option Bool)) (j a b : Nat) (h : kIn K j a b) :
    kIn (K ++ L) j a b := by
  obtain ⟨u, hu, h1⟩ := h
  exact ⟨u, List.mem_append_left _ hu, h1⟩

theorem kOut_app (n : Nat) (K L : List (UPt × Option Bool)) (j a b : Nat) (h : kOut n K j a b) :
    kOut n (K ++ L) j a b := by
  rcases h with h | h | ⟨u, hu, h1⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨u, List.mem_append_left _ hu, h1⟩)

theorem ucorner_mod (a x : Nat) (hx : 0 < x) : (a*x+x-1) % x = x-1 := by
  have e : a*x+x-1 = (x-1) + x*a := by
    have : a*x = x*a := Nat.mul_comm _ _
    omega
  rw [e, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

open Classical in
theorem mem_unres (m n : Nat) (K : List (UPt × Option Bool)) (x' : Nat) (p : UPt) :
    p ∈ unres m n K x' ↔ (p.1 < m ∧ p.2.1 < n ∧ p.2.2 < n) ∧ p.2.1 % x' = x'-1 ∧
      p.2.2 % x' = x'-1 ∧ ¬ kIn K p.1 p.2.1 p.2.2 ∧ ¬ kOut n K p.1 p.2.1 p.2.2 := by
  unfold unres
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
    Finset.mem_range, Finset.mem_range]

theorem sound_run {ρ : Type} (R m n q e : Nat) (dec : UPt → ρ → Bool) (col : UPt → ρ)
    (y : Nat → List (Option ρ)) (hL : ALeg R e (stratP R m n q dec) y col) :
    ∀ i, i ≤ R → Sound m n dec col (runS R m n q dec (uhst y i)).1 := by
  intro i
  induction i with
  | zero =>
    intro _ u o h
    rw [runS_zero] at h
    simp at h
  | succ i ih =>
    intro hi u o hu
    rw [runS_succ] at hu
    unfold stepS at hu
    rw [List.mem_append] at hu
    rcases hu with hu | hu
    · exact ih (by omega) u o hu
    · rw [List.mem_map] at hu
      obtain ⟨⟨p, r⟩, hpr, he⟩ := hu
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he2⟩ := he
      cases r with
      | none => simp at he2
      | some r =>
        have he3 : dec p r = o := by simpa using he2
        have hsw := uzip_swap col _ _ _ _ hpr
        have hleg := (hL.1 i (by omega)).2 _ hsw
        have hr : r = col p := by
          rcases hleg with h | ⟨_, h⟩
          · exact Option.some.inj h
          · exact absurd h (by simp)
        have hp := (mem_unres _ _ _ _ _).1 (Finset.mem_toList.1 (List.of_mem_zip hpr).1)
        refine ⟨hp.1, ?_⟩
        rw [← he3, hr]

theorem uzip_mem {α β : Type} : ∀ (L : List α) (z : List β) (p : α), p ∈ L →
    L.length ≤ z.length → ∃ o, (p, o) ∈ L.zip z
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: L, b :: z, p, h, hl => by
      rw [List.mem_cons] at h
      rcases h with h | h
      · exact ⟨b, by rw [h, List.zip_cons_cons]; exact List.mem_cons_self⟩
      · obtain ⟨o, ho⟩ := uzip_mem L z p h (by simp at hl; omega)
        exact ⟨o, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ ho⟩

open Classical in
theorem zc_step {ρ : Type} (R m n q e : Nat) (dec : UPt → ρ → Bool) (col : UPt → ρ)
    (y : Nat → List (Option ρ)) (hL : ALeg R e (stratP R m n q dec) y col) (i : Nat) (hi : i < R) :
    zc m n (runS R m n q dec (uhst y (i+1))).1 (2^((runS R m n q dec (uhst y (i+1))).2.1)) ≤
      ((y i).filter (fun x => @decide (x = none) (Classical.propDecidable _))).length := by
  rw [runS_succ]
  set st := runS R m n q dec (uhst y i) with hst
  unfold stepS
  dsimp only
  set x := 2^(kOf R m n q st) with hx
  set K' := st.1 ++ ((bankOf R m n q st).zip (y i)).map (fun pr => (pr.1, pr.2.map (dec pr.1)))
    with hK'
  have hxpos : 0 < x := by rw [hx]; positivity
  have hlen : (y i).length = (bankOf R m n q st).length := (hL.1 i hi).1
  unfold zc
  refine le_trans (Finset.card_le_card_of_injOn (t := (bankOf R m n q st).toFinset.filter
      (fun c => ∀ pr ∈ (y i).zip (bankOf R m n q st), pr.2 = c → pr.1 = none))
      (fun t : UPt => (t.1, t.2.1*x+x-1, t.2.2*x+x-1)) ?_ ?_) ?_
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
      Finset.mem_range, Finset.mem_range, Finset.mem_range] at ht
    obtain ⟨⟨hj, ha, hb⟩, hki, hko⟩ := ht
    rw [Finset.mem_coe, Finset.mem_filter]
    have hc_in : (t.1, t.2.1*x+x-1, t.2.2*x+x-1) ∈ unres m n st.1 x := by
      rw [mem_unres]
      refine ⟨⟨hj, ?_, ?_⟩, ucorner_mod _ _ hxpos, ucorner_mod _ _ hxpos,
        fun h => hki (kIn_app _ _ _ _ _ h), fun h => hko (kOut_app _ _ _ _ _ _ h)⟩
      · exact not_le.mp (fun h => hko (Or.inl h))
      · exact not_le.mp (fun h => hko (Or.inr (Or.inl h)))
    refine ⟨?_, ?_⟩
    · rw [List.mem_toFinset]
      exact Finset.mem_toList.2 hc_in
    · intro pr hpr hpe
      rcases hpo : pr.1 with _ | r
      · rfl
      · exfalso
        have hsw : (pr.2, pr.1) ∈ (bankOf R m n q st).zip (y i) := by
          rw [← List.zip_swap]
          exact List.mem_map.2 ⟨pr, hpr, rfl⟩
        rw [hpe, hpo] at hsw
        have hmem : ((t.1, t.2.1*x+x-1, t.2.2*x+x-1),
            some (dec (t.1, t.2.1*x+x-1, t.2.2*x+x-1) r)) ∈ K' := by
          rw [hK']
          exact List.mem_append_right _ (List.mem_map.2 ⟨_, hsw, rfl⟩)
        cases hd : dec (t.1, t.2.1*x+x-1, t.2.2*x+x-1) r with
        | true =>
          rw [hd] at hmem
          exact hki ⟨_, hmem, rfl, le_refl _, le_refl _⟩
        | false =>
          rw [hd] at hmem
          exact hko (Or.inr (Or.inr ⟨_, hmem, rfl, le_refl _, le_refl _⟩))
  · intro t ht t' ht' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    have h2' : t.2.1 * x = t'.2.1 * x := by omega
    have h3' : t.2.2 * x = t'.2.2 * x := by omega
    exact Prod.ext h1 (Prod.ext (Nat.eq_of_mul_eq_mul_right hxpos h2')
      (Nat.eq_of_mul_eq_mul_right hxpos h3'))
  · exact ub_blank_count _ _ _ (Finset.nodup_toList _) hlen (Finset.filter_subset _ _)
      (fun c hc => (Finset.mem_filter.1 hc).2)

theorem cost_le {ρ : Type} (R m n q : Nat) (dec : UPt → ρ → Bool) (col : UPt → ρ)
    (hI : IdealC m n dec col) (st : USt) (hS : Sound m n dec col st.1)
    (hk : kOf R m n q st ≤ st.2.1) :
    (bankOf R m n q st).length ≤ tv m n st.1 (2^st.2.1) * 4^(st.2.1 - kOf R m n q st) := by
  have e : 2^(kOf R m n q st) * 2^(st.2.1 - kOf R m n q st) = 2^st.2.1 := by
    rw [← pow_add]; congr 1; omega
  have h := ub_round m n (2^(kOf R m n q st)) (2^(st.2.1 - kOf R m n q st)) (by positivity)
    (by positivity) (gT m n dec col) (kIn st.1) (kOut n st.1) hI
    (kIn_sound m n dec col st.1 hS hI) (kOut_sound m n dec col st.1 hS hI)
    (kIn_mono st.1) (kOut_mono n st.1)
  rw [e] at h
  have e4 : 2^(st.2.1 - kOf R m n q st) * 2^(st.2.1 - kOf R m n q st) =
      4^(st.2.1 - kOf R m n q st) := by
    rw [← mul_pow]; norm_num
  rw [e4] at h
  unfold bankOf
  rw [Finset.length_toList]
  exact h

theorem tv_le (m n : Nat) (K : List (UPt × Option Bool)) (x : Nat) (hn : 1 ≤ n) (hx : 1 ≤ x) :
    tv m n K x ≤ 2*m*n + 2*zc m n K x := by
  unfold tv
  have hN : (n+x-1)/x ≤ n := by
    apply Nat.div_le_of_le_mul
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n-1, by omega⟩
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x-1, by omega⟩
    have : n' + 1 + (x' + 1) - 1 = n' + x' + 1 := by omega
    rw [this]
    nlinarith
  have h1 := Nat.mul_le_mul_left m (show 2*((n+x-1)/x) - 1 ≤ 2*n by omega)
  have h2 : m * (2*n) = 2*m*n := by ring
  omega

open Classical in
theorem zc_zero (m n : Nat) (hn : 1 ≤ n) : zc m n [] (2^(kz n)) = 0 := by
  unfold zc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ h
  apply h.2
  left
  have := (kz_spec n hn).1
  have : 2^(kz n) - 1 ≤ t.2.1 * 2^(kz n) + 2^(kz n) - 1 := by omega
  omega

theorem ub_mnq (m n q E R : Nat) (hR : 2 ≤ R) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (test : ∀ j : Nat, j < R → m^(2^(R-j)-1) * n^(2^(R-j)) * E^j ≤ q^(2^(R-j)+j-1))
    (hE : E ≤ m*n^2) : m*n ≤ q ∧ E ≤ q := by
  have h4R : 4 ≤ 2^R := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^R := Nat.pow_le_pow_right (by norm_num) hR
  have hmnq : m*n ≤ q := by
    have t0 := ub_testD m n q E R R 0 (2^R) test (by omega) (by omega) rfl
    rw [pow_zero, mul_one, Nat.add_zero] at t0
    have h1 : (m*n)^(2^R-1) ≤ q^(2^R-1) := by
      calc (m*n)^(2^R-1) = m^(2^R-1) * n^(2^R-1) := mul_pow _ _ _
        _ ≤ m^(2^R-1) * n^(2^R) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))
        _ ≤ q^(2^R-1) := t0
    by_contra hc
    have := Nat.pow_lt_pow_left (not_le.mp hc) (show 2^R-1 ≠ 0 by omega)
    omega
  refine ⟨hmnq, ?_⟩
  have t1 := ub_testD m n q E R 1 (R-1) 2 test (by omega) (by omega) (by norm_num)
  rw [show 2+(R-1)-1 = R by omega, show (2:Nat)-1 = 1 from rfl, pow_one] at t1
  have h1 : E^R ≤ q^R := by
    calc E^R = E * E^(R-1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ (m*n^2) * E^(R-1) := Nat.mul_le_mul_right _ hE
      _ ≤ q^R := t1
  by_contra hc
  have := Nat.pow_lt_pow_left (not_le.mp hc) (show R ≠ 0 by omega)
  omega

open Classical in
theorem unres_card (m n : Nat) (K : List (UPt × Option Bool)) (x' : Nat) :
    (unres m n K x').card ≤ m*n^2 := by
  unfold unres
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range, sq]

theorem ub_main {ρ : Type} (m n q e R : Nat) (dec : UPt → ρ → Bool) (hR : 2 ≤ R) (hm : 1 ≤ m)
    (hn : 1 ≤ n)
    (test : ∀ j : Nat, j < R →
      m^(2^(R-j)-1) * n^(2^(R-j)) * (min e (m*n^2))^j ≤ q^(2^(R-j)+j-1)) :
    (∀ h, ∀ p ∈ stratP R m n q dec h, p.1 < m ∧ p.2.1 < n ∧ p.2.2 < n) ∧
    (∀ (col : UPt → ρ) (y : Nat → List (Option ρ)), IdealC m n dec col →
      ALeg R e (stratP R m n q dec) y col →
      ∑ i ∈ Finset.range R, (stratP R m n q dec (uhst y i)).length ≤ 16*R*q) ∧
    (∀ (col col' : UPt → ρ) (y : Nat → List (Option ρ)), IdealC m n dec col →
      IdealC m n dec col' → ALeg R e (stratP R m n q dec) y col →
      ALeg R e (stratP R m n q dec) y col' →
      ∀ p : UPt, p.1 < m → p.2.1 < n → p.2.2 < n → dec p (col p) = dec p (col' p)) := by
  obtain ⟨hmnq, hEq⟩ := ub_mnq m n q (min e (m*n^2)) R hR hm hn test (min_le_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro h p hp
    exact ((mem_unres _ _ _ _ _).1 (Finset.mem_toList.1 hp)).1
  · intro col y hI hL
    have hidx := runS_idx R m n q dec y
    have hS : ∀ i, i ≤ R → Sound m n dec col (runS R m n q dec (uhst y i)).1 :=
      sound_run R m n q e dec col y hL
    have hksucc : ∀ i, (runS R m n q dec (uhst y (i+1))).2.1 =
        kOf R m n q (runS R m n q dec (uhst y i)) := by
      intro i
      rw [runS_succ]
      rfl
    have hnb : ∀ i, i < R →
        ((y i).filter (fun x => @decide (x = none) (Classical.propDecidable _))).length ≤
          min e (m*n^2) := by
      intro i hi
      apply le_min
      · exact le_trans (Finset.single_le_sum (f := fun i =>
          ((y i).filter (fun x => @decide (x = none) (Classical.propDecidable _))).length)
          (fun j _ => Nat.zero_le _) (Finset.mem_range.2 hi)) hL.2
      · refine le_trans (List.length_filter_le _ _) ?_
        rw [(hL.1 i hi).1]
        unfold stratP bankOf
        rw [Finset.length_toList]
        exact unres_card _ _ _ _
    have hz : ∀ i, i < R →
        zc m n (runS R m n q dec (uhst y i)).1 (2^((runS R m n q dec (uhst y i)).2.1)) ≤
          (if 0 < i ∧ i < R then
            ((y (i-1)).filter (fun x => @decide (x = none) (Classical.propDecidable _))).length
           else 0) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        rw [runS_zero]
        exact (le_of_eq (zc_zero m n hn)).trans (Nat.zero_le _)
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [if_pos ⟨h0, hi⟩, show i' + 1 - 1 = i' by omega]
        exact zc_step R m n q e dec col y hL i' (by omega)
    have htv : ∀ i, i < R →
        tv m n (runS R m n q dec (uhst y i)).1 (2^((runS R m n q dec (uhst y i)).2.1)) ≤ 16*q := by
      intro i hi
      have h1 := tv_le m n (runS R m n q dec (uhst y i)).1 (2^((runS R m n q dec (uhst y i)).2.1))
        hn Nat.one_le_two_pow
      have h2 := hz i hi
      have h3 : (if 0 < i ∧ i < R then
            ((y (i-1)).filter (fun x => @decide (x = none) (Classical.propDecidable _))).length
           else 0) ≤ min e (m*n^2) := by
        split_ifs with hc
        · exact hnb (i-1) (by omega)
        · exact Nat.zero_le _
      nlinarith
    have hk1 : ∀ i, i + 1 < R → kOf R m n q (runS R m n q dec (uhst y i)) =
        chk m n q (runS R m n q dec (uhst y i)).1 (runS R m n q dec (uhst y i)).2.1 := by
      intro i hi
      unfold kOf
      rw [hidx i, if_pos hi]
    have hk2 : kOf R m n q (runS R m n q dec (uhst y (R-1))) = 0 := by
      unfold kOf
      rw [hidx (R-1), if_neg (by omega)]
    refine ub_account m n q (min e (m*n^2)) R (fun i => (runS R m n q dec (uhst y i)).2.1)
      (fun i => if i < R then
        zc m n (runS R m n q dec (uhst y i)).1 (2^((runS R m n q dec (uhst y i)).2.1)) else 0)
      (fun i => if 0 < i ∧ i < R then
        ((y (i-1)).filter (fun x => @decide (x = none) (Classical.propDecidable _))).length else 0)
      (fun i => (stratP R m n q dec (uhst y i)).length)
      hR hm hn test (min_le_right _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      try dsimp only
      split_ifs with hc
      · exact hnb (i-1) (by omega)
      · exact Nat.zero_le _
    · try dsimp only
      rw [if_neg (by omega)]
    · intro i
      try dsimp only
      by_cases h1 : i < R
      · rw [if_pos h1]
        exact hz i h1
      · rw [if_neg h1]
        exact Nat.zero_le _
    · try dsimp only
      rw [runS_zero]
      exact (kz_spec n hn).2
    · intro i hi
      try dsimp only
      rw [hksucc i, hk1 i hi]
      exact (chk_spec m n q _ _ (htv i (by omega))).1
    · intro i hi
      try dsimp only
      rw [hksucc i, hk1 i hi, if_pos (by omega : i < R)]
      have := (chk_spec m n q _ _ (htv i (by omega))).2.2
      unfold tv at this
      exact this
    · intro i hi
      try dsimp only
      have hkk := (chk_spec m n q _ _ (htv i (by omega))).1
      rw [← hk1 i hi] at hkk
      have h1 := cost_le R m n q dec col hI (runS R m n q dec (uhst y i)) (hS i (by omega)) hkk
      have h2 := (chk_spec m n q _ _ (htv i (by omega))).2.1
      rw [← hk1 i hi] at h2
      exact le_trans h1 h2
    · try dsimp only
      have h1 := cost_le R m n q dec col hI (runS R m n q dec (uhst y (R-1)))
        (hS (R-1) (by omega)) (by rw [hk2]; exact Nat.zero_le _)
      rw [hk2, Nat.sub_zero] at h1
      rw [if_pos (by omega : R - 1 < R)]
      unfold tv at h1
      exact h1
  · intro col col' y hI hI' hL hL' p hp1 hp2 hp3
    have hS := sound_run R m n q e dec col y hL R (le_refl _)
    have hS' := sound_run R m n q e dec col' y hL' R (le_refl _)
    have hres : kIn (runS R m n q dec (uhst y R)).1 p.1 p.2.1 p.2.2 ∨
        kOut n (runS R m n q dec (uhst y R)).1 p.1 p.2.1 p.2.2 := by
      have hk2 : kOf R m n q (runS R m n q dec (uhst y (R-1))) = 0 := by
        unfold kOf
        rw [runS_idx, if_neg (by omega)]
      have hlen : (y (R-1)).length = (bankOf R m n q (runS R m n q dec (uhst y (R-1)))).length :=
        (hL.1 (R-1) (by omega)).1
      have hlegR : ∀ pr ∈ (y (R-1)).zip
          ((bankOf R m n q (runS R m n q dec (uhst y (R-1)))).map col),
          pr.1 = some pr.2 ∨ (R-1+1 < R ∧ pr.1 = none) := (hL.1 (R-1) (by omega)).2
      have e := runS_succ R m n q dec y (R-1)
      rw [show R - 1 + 1 = R by omega] at e
      rw [e]
      generalize runS R m n q dec (uhst y (R-1)) = st at hk2 hlen hlegR ⊢
      unfold stepS
      dsimp only
      by_cases hr : kIn st.1 p.1 p.2.1 p.2.2 ∨ kOut n st.1 p.1 p.2.1 p.2.2
      · rcases hr with h | h
        · exact Or.inl (kIn_app _ _ _ _ _ h)
        · exact Or.inr (kOut_app _ _ _ _ _ _ h)
      · have hr' := not_or.1 hr
        have hpu : p ∈ unres m n st.1 (2^(kOf R m n q st)) := by
          rw [hk2, mem_unres]
          exact ⟨⟨hp1, hp2, hp3⟩, by simp [Nat.mod_one], by simp [Nat.mod_one], hr'.1, hr'.2⟩
        have hpb : p ∈ bankOf R m n q st := Finset.mem_toList.2 hpu
        obtain ⟨o, ho⟩ := uzip_mem _ _ p hpb (le_of_eq hlen.symm)
        have hsw := uzip_swap col _ _ _ _ ho
        have hleg := hlegR _ hsw
        have hoe : o = some (col p) := by
          rcases hleg with h | ⟨h, _⟩
          · exact h
          · omega
        subst hoe
        have hmem : (p, some (dec p (col p))) ∈ st.1 ++ ((bankOf R m n q st).zip (y (R-1))).map
            (fun pr => (pr.1, pr.2.map (dec pr.1))) :=
          List.mem_append_right _ (List.mem_map.2 ⟨_, ho, rfl⟩)
        cases hd : dec p (col p) with
        | true =>
          rw [hd] at hmem
          exact Or.inl ⟨p, hmem, rfl, le_refl _, le_refl _⟩
        | false =>
          rw [hd] at hmem
          exact Or.inr (Or.inr (Or.inr ⟨p, hmem, rfl, le_refl _, le_refl _⟩))
    rcases hres with h | h
    · have a1 := (kIn_sound m n dec col _ hS hI _ _ _ h).2.2.2
      have a2 := (kIn_sound m n dec col' _ hS' hI' _ _ _ h).2.2.2
      have b1 : dec p (col p) = true := a1
      have b2 : dec p (col' p) = true := a2
      rw [b1, b2]
    · have a1 := kOut_sound m n dec col _ hS hI _ _ _ h
      have a2 := kOut_sound m n dec col' _ hS' hI' _ _ _ h
      have b1 : dec p (col p) ≠ true := fun hc => a1 ⟨hp1, hp2, hp3, hc⟩
      have b2 : dec p (col' p) ≠ true := fun hc => a2 ⟨hp1, hp2, hp3, hc⟩
      simp only [ne_eq, Bool.not_eq_true] at b1 b2
      rw [b1, b2]

noncomputable def decR (s b : Nat) (z : UPt) (r : Fin 3) : Bool :=
  @decide (r = fullC s b (emb s b z).1 (emb s b z).2) (Classical.propDecidable _)

theorem count_upper_of (s b : Nat) (hs : 2 ≤ s) (hb : 0 < b)
    (hGcomp : ∀ f : Nat → Nat → Fin 3, Prp s b f → Off s b f →
      ∃ D : Nat × Nat × Nat → Prop, Dn D ∧
        (∀ z, D z → z.1 < (s-1)^2 ∧ z.2.1 ≤ b ∧ z.2.2 ≤ b) ∧
        ∀ x y, inV s b x y → f x y = Gam s b D x y)
    (hemb : ∀ k i j : Nat, k < (s-1)^2 → i ≤ b → j ≤ b →
      inJ s b (ex s b k i) (ey s b k j) ∧ lc s b (ex s b k i, ey s b k j) = (k, i, j))
    (hlc : ∀ x y : Nat, inJ s b x y → jk s b x y < (s-1)^2 ∧ lx b x y ≤ b ∧ ly b x y ≤ b ∧
      ex s b (jk s b x y) (lx b x y) = x ∧ ey s b (jk s b x y) (ly b x y) = y)
    (hne : ∀ x y : Nat, inJ s b x y → aC s b x y ≠ fullC s b x y)
    (hnb : ∀ x : Nat, x % (b+3) ≤ b →
      (¬ (x ≤ b ∨ s*(b+3) ≤ x) ↔ (1 ≤ x / (b+3) ∧ x / (b+3) < s)))
    (hAbs : ∀ R e q : Nat, 2 ≤ R →
      (∀ j : Nat, j < R → ((s-1)^2)^(2^(R-j)-1) * (b+1)^(2^(R-j)) *
        (min e ((s-1)^2*(b+1)^2))^j ≤ q^(2^(R-j)+j-1)) →
      ∃ P' : List (List (Option (Fin 3))) → List UPt,
        (∀ h, ∀ z ∈ P' h, z.1 < (s-1)^2 ∧ z.2.1 < b+1 ∧ z.2.2 < b+1) ∧
        (∀ col : UPt → Fin 3, IdealC ((s-1)^2) (b+1) (decR s b) col → ∀ y : Nat → List (Option (Fin 3)),
          ALeg R e P' y col → ∑ i ∈ Finset.range R, (P' (uhst y i)).length ≤ 16*R*q) ∧
        (∀ col col' : UPt → Fin 3, IdealC ((s-1)^2) (b+1) (decR s b) col →
          IdealC ((s-1)^2) (b+1) (decR s b) col' → ∀ y : Nat → List (Option (Fin 3)),
          ALeg R e P' y col → ALeg R e P' y col' →
          ∀ z : UPt, z.1 < (s-1)^2 → z.2.1 < b+1 → z.2.2 < b+1 → decR s b z (col z) = decR s b z (col' z))) :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let p := b+3
  let D := s*p+b
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
    (fun v => band v.1 ∨ band v.2)
  let proper := fun (f : C) => ∀ v ∈ V,
    ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
  let agree := fun (U : Finset (Nat × Nat)) (f g : C) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
  let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
  let n := b+1
  let m := (s-1)^2
  let a : C := aC s b
  let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
  let X := Nat × Nat
  let Y := List (Option (Fin 3))
  let hist := fun (y : Nat → Y) (i : Nat) => List.ofFn (fun j : Fin i => y j.val)
  ∀ R e : Nat, 2 ≤ R →
    let legal := fun (P : List Y → List X) (y : Nat → Y) (c : C) =>
      (∀ i : Fin R,
        let bank := P (hist y i.val)
        let word := bank.map (fun v => c v.1 v.2)
        let z := y i.val
        z.length = bank.length ∧
          ∀ pair ∈ z.zip word, pair.1 = some pair.2 ∨ (i.val+1 < R ∧ pair.1 = none)) ∧
      (∑ i : Fin R, ((y i.val).filter (fun x => decide (x = none))).length) ≤ e
    let works := fun (q : Nat) => ∃ P : List Y → List X,
      (∀ past, ∀ v ∈ P past, v ∈ J) ∧
      (∀ (c : C) (y : Nat → Y), fits c → legal P y c →
        (∑ i : Fin R, (P (hist y i.val)).length) ≤ q) ∧
      ∀ (c l : C) (y : Nat → Y), fits c → fits l → legal P y c → legal P y l → agree V c l
    let test := fun (q : Nat) => ∀ j : Nat, j < R →
      let d : Nat := 2^(R-j)
      m^(d-1) * n^d * (min e (m*n^2))^j ≤ q^(d+j-1)
    ∀ q : Nat, test q → works (16*R*q) := by
  intro p D C band border V proper agree J n m a fits X Y hist R e hR legal works test q htest
  classical
  have hV : ∀ v : Nat × Nat, v ∈ V ↔ inV s b v.1 v.2 := by
    intro v
    simp only [V, band, D, p, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    unfold inV
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
  have hJ : ∀ v : Nat × Nat, v ∈ J ↔ inJ s b v.1 v.2 := by
    intro v
    simp only [J, Finset.mem_filter]
    rw [hV v]
    simp only [band, border, p]
    constructor
    · rintro ⟨_, h3, h4, h5, h6⟩
      have a1 := (hnb v.1 h3).1 h5
      have a2 := (hnb v.2 h4).1 h6
      exact ⟨h3, h4, a1.1, a1.2, a2.1, a2.2⟩
    · intro h
      unfold inJ at h
      have c1 := (Nat.div_lt_iff_lt_mul (show 0 < b+3 by omega)).1 h.2.2.2.1
      have c2 := (Nat.div_lt_iff_lt_mul (show 0 < b+3 by omega)).1 h.2.2.2.2.2
      refine ⟨⟨by omega, by omega, Or.inl h.1⟩, h.1, h.2.1,
        (hnb v.1 h.1).2 ⟨h.2.2.1, h.2.2.2.1⟩, (hnb v.2 h.2.1).2 ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
  have hprop : ∀ f : C, proper f ↔ Prp s b f := by
    intro f
    constructor
    · intro h x y hxy
      have := h (x, y) ((hV (x, y)).2 hxy)
      exact ⟨fun h1 => this.1 ((hV (x+1, y)).2 h1), fun h2 => this.2 ((hV (x, y+1)).2 h2)⟩
    · intro h v hv
      have := h v.1 v.2 ((hV v).1 hv)
      exact ⟨fun h1 => this.1 ((hV (v.1+1, v.2)).1 h1), fun h2 => this.2 ((hV (v.1, v.2+1)).1 h2)⟩
  have toOff : ∀ f : C, fits f → Off s b f := by
    intro f hf x y hv hj
    let _i : ∀ P : Prop, Decidable P := Classical.propDecidable
    exact hf.2 (x, y) (Finset.mem_sdiff.2 ⟨(hV (x, y)).2 hv, fun h' => hj ((hJ (x, y)).1 h')⟩)
  have hJV : ∀ x y, inJ s b x y → inV s b x y := by
    intro x y h
    let _i : ∀ P : Prop, Decidable P := Classical.propDecidable
    exact (hV (x, y)).1 (Finset.mem_of_mem_filter _ ((hJ (x, y)).2 h))

  have KL : ∀ f : C, fits f → ∃ Df : Nat × Nat × Nat → Prop, Dn Df ∧
      ∀ z : UPt, z.1 < (s-1)^2 → z.2.1 < b+1 → z.2.2 < b+1 →
        f (emb s b z).1 (emb s b z).2 = (if Df z then fullC s b (emb s b z).1 (emb s b z).2
          else aC s b (emb s b z).1 (emb s b z).2) ∧
        (decR s b z (f (emb s b z).1 (emb s b z).2) = true ↔ Df z) := by
    intro f hf
    obtain ⟨Df, hDn, -, hfG⟩ := hGcomp f ((hprop f).1 hf.1) (toOff f hf)
    refine ⟨Df, hDn, ?_⟩
    rintro ⟨k, i, j⟩ hk hi hj
    simp only at hk hi hj
    obtain ⟨hJe, hlce⟩ := hemb k i j hk (by omega) (by omega)
    have e1 : f (emb s b (k, i, j)).1 (emb s b (k, i, j)).2 =
        (if Df (k, i, j) then fullC s b (emb s b (k, i, j)).1 (emb s b (k, i, j)).2
          else aC s b (emb s b (k, i, j)).1 (emb s b (k, i, j)).2) := by
      simp only [emb]
      rw [hfG _ _ (hJV _ _ hJe)]
      unfold Gam
      rw [hlce]
      by_cases hd : Df (k, i, j)
      · rw [if_pos ⟨hJe, hd⟩, if_pos hd]
      · rw [if_neg (fun h => hd h.2), if_neg hd]
    refine ⟨e1, ?_⟩
    rw [e1]
    unfold decR
    by_cases hd : Df (k, i, j)
    · rw [if_pos hd]; simp [hd]
    · rw [if_neg hd]
      simp only [hd, iff_false, decide_eq_true_eq]
      exact hne _ _ hJe
  have hIdeal : ∀ f : C, fits f → IdealC ((s-1)^2) (b+1) (decR s b)
      (fun z => f (emb s b z).1 (emb s b z).2) := by
    intro f hf
    obtain ⟨Df, hDn, hK⟩ := KL f hf
    intro k x y x' y' hx hy hg
    obtain ⟨h1, h2, h3, h4⟩ := hg
    have hd := (hK (k, x', y') h1 h2 h3).2.mp h4
    refine ⟨h1, by omega, by omega, ?_⟩
    exact (hK (k, x, y) h1 (by simp; omega) (by simp; omega)).2.mpr (hDn k x' y' x y hd hx hy)
  obtain ⟨P', hdom, hcnt, hident⟩ := hAbs R e q hR htest
  have hleg : ∀ (c : C) (y : Nat → Y), legal (fun h => (P' h).map (emb s b)) y c →
      ALeg R e P' y (fun z => c (emb s b z).1 (emb s b z).2) := by
    intro c y hl
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hl.1 ⟨i, hi⟩
      refine ⟨by rw [List.length_map] at h1; exact h1, ?_⟩
      intro pr hpr
      apply h2 pr
      rw [List.map_map]
      exact hpr
    · have := hl.2
      rw [Fin.sum_univ_eq_sum_range (fun i => ((y i).filter
        (fun x => @decide (x = none) (Classical.propDecidable _))).length) R] at this
      exact this
  refine ⟨fun h => (P' h).map (emb s b), ?_, ?_, ?_⟩
  · intro past v hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hk, hi, hj⟩ := hdom past z hz
    exact (hJ _).2 (hemb z.1 z.2.1 z.2.2 hk (by omega) (by omega)).1
  · intro c y hc hl
    have := hcnt _ (hIdeal c hc) y (hleg c y hl)
    rw [Fin.sum_univ_eq_sum_range (fun i => ((P' (hist y i)).map (emb s b)).length) R]
    simpa [uhst] using this
  · intro c l y hc hl hLc hLl
    have hid := hident _ _ (hIdeal c hc) (hIdeal l hl) y (hleg c y hLc) (hleg l y hLl)
    obtain ⟨Dc, -, hKc⟩ := KL c hc
    obtain ⟨Dl, -, hKl⟩ := KL l hl
    intro v hv
    by_cases hj : inJ s b v.1 v.2
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hlc v.1 v.2 hj
      have hz := hid (jk s b v.1 v.2, lx b v.1 v.2, ly b v.1 v.2) g1 (by simp; omega) (by simp; omega)
      have ec := hKc (jk s b v.1 v.2, lx b v.1 v.2, ly b v.1 v.2) g1 (by simp; omega) (by simp; omega)
      have el := hKl (jk s b v.1 v.2, lx b v.1 v.2, ly b v.1 v.2) g1 (by simp; omega) (by simp; omega)
      simp only [emb, g4, g5] at ec el hz
      have hiff : Dc (jk s b v.1 v.2, lx b v.1 v.2, ly b v.1 v.2) ↔
          Dl (jk s b v.1 v.2, lx b v.1 v.2, ly b v.1 v.2) := by
        rw [← ec.2, ← el.2, hz]
      rw [ec.1, el.1]
      by_cases hd : Dc (jk s b v.1 v.2, lx b v.1 v.2, ly b v.1 v.2)
      · rw [if_pos hd, if_pos (hiff.mp hd)]
      · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h))]
    · have hvV := (hV v).1 hv
      rw [toOff c hc v.1 v.2 hvV hj, toOff l hl v.1 v.2 hvV hj]

theorem count_goal (s b : Nat) (hs : 2 ≤ s) (hb : 0 < b) : CountGoal s b := by
  unfold CountGoal
  intro p D C band border V proper agree J n m a fits X Y hist R e hR legal works test q
  have hAbs : ∀ R e q : Nat, 2 ≤ R →
      (∀ j : Nat, j < R → ((s-1)^2)^(2^(R-j)-1) * (b+1)^(2^(R-j)) *
        (min e ((s-1)^2*(b+1)^2))^j ≤ q^(2^(R-j)+j-1)) →
      ∃ P' : List (List (Option (Fin 3))) → List UPt,
        (∀ h, ∀ z ∈ P' h, z.1 < (s-1)^2 ∧ z.2.1 < b+1 ∧ z.2.2 < b+1) ∧
        (∀ col : UPt → Fin 3, IdealC ((s-1)^2) (b+1) (decR s b) col → ∀ y : Nat → List (Option (Fin 3)),
          ALeg R e P' y col → ∑ i ∈ Finset.range R, (P' (uhst y i)).length ≤ 16*R*q) ∧
        (∀ col col' : UPt → Fin 3, IdealC ((s-1)^2) (b+1) (decR s b) col →
          IdealC ((s-1)^2) (b+1) (decR s b) col' → ∀ y : Nat → List (Option (Fin 3)),
          ALeg R e P' y col → ALeg R e P' y col' →
          ∀ z : UPt, z.1 < (s-1)^2 → z.2.1 < b+1 → z.2.2 < b+1 →
            decR s b z (col z) = decR s b z (col' z)) := by
    intro R e q hR ht
    have H := ub_main ((s-1)^2) (b+1) q e R (decR s b) hR (Nat.one_le_pow _ _ (by omega))
      (by omega) ht
    exact ⟨stratP R ((s-1)^2) (b+1) q (decR s b), H.1, fun col hI y hA => H.2.1 col y hI hA,
      fun col col' h1 h2 y a1 a2 => H.2.2 col col' y h1 h2 a1 a2⟩
  exact ⟨count_upper_of s b hs hb (Gam_complete s b hs) (emb_spec s b hs)
      (fun x y h => emb_lc s b x y hs h) (a_ne_full s b) (nb_iff s b) hAbs R e hR q,
    count_lower s b hs hb (Gam_dep s b) (Gam_off s b) (Gam_prp s b) (emb_spec s b hs) (sep s b hs)
      (nb_iff s b) R e hR q⟩

end PEqualNP.Outside.L_lib_2335

theorem PEqualNP.Outside.L_lib_2335 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b : Nat, 2 ≤ s → 0 < b →
  let p := b+3
  let D := s*p+b
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
    (fun v => band v.1 ∨ band v.2)
  let affine := fun (x y : Nat) => (x+y) % 3
  let proper := fun (f : C) => ∀ v ∈ V,
    ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let wind := fun (f : C) (a : F) =>
    let x := a.1.val*p+b
    let y := a.2.val*p+b
    (∑ i ∈ Finset.range 3, (dx f (x+i) y + dy f (x+3) (y+i) -
      dx f (x+i) (y+3) - dy f x (y+i))) / 6
  let agree := fun (U : Finset (Nat × Nat)) (f g : C) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
  let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
  let n := b+1
  let m := (s-1)^2
  ∃ a : C, proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
     let X := Nat × Nat
     let Y := List (Option (Fin 3))
     let hist := fun (y : Nat → Y) (i : Nat) => List.ofFn (fun j : Fin i => y j.val)
     (∀ c : C, fits c → wind c = wind a) ∧
     ∀ R e : Nat, 2 ≤ R →
       let legal := fun (P : List Y → List X) (y : Nat → Y) (c : C) =>
         (∀ i : Fin R,
           let bank := P (hist y i.val)
           let word := bank.map (fun v => c v.1 v.2)
           let z := y i.val
           z.length = bank.length ∧
             ∀ pair ∈ z.zip word, pair.1 = some pair.2 ∨ (i.val+1 < R ∧ pair.1 = none)) ∧
         (∑ i : Fin R, ((y i.val).filter (fun x => decide (x = none))).length) ≤ e
       let works := fun (q : Nat) => ∃ P : List Y → List X,
         (∀ past, ∀ v ∈ P past, v ∈ J) ∧
         (∀ (c : C) (y : Nat → Y), fits c → legal P y c →
           (∑ i : Fin R, (P (hist y i.val)).length) ≤ q) ∧
         ∀ (c l : C) (y : Nat → Y), fits c → fits l → legal P y c → legal P y l → agree V c l
       let test := fun (q : Nat) => ∀ j : Nat, j < R →
         let d : Nat := 2^(R-j)
         m^(d-1) * n^d * (min e (m*n^2))^j ≤ q^(d+j-1)
       ∀ q : Nat, (test q → works (16*R*q)) ∧ (works q → test ((128*(R+1))^R*q)))) := by
  exact PEqualNP.Outside.L_lib_2335.final_of PEqualNP.Outside.L_lib_2335.count_goal
