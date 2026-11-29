import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2374

def bnd (b x : Nat) : Prop := x ≤ b ∨ (b+3 ≤ x ∧ x ≤ 2*b+3) ∨ 2*b+6 ≤ x
def inV (b x y : Nat) : Prop := x ≤ 3*b+6 ∧ y ≤ 3*b+6 ∧ (bnd b x ∨ bnd b y)
def inJ (b x y : Nat) : Prop := b+3 ≤ x ∧ x ≤ 2*b+3 ∧ b+3 ≤ y ∧ y ≤ 2*b+3

def ofs (b x y : Nat) : Nat :=
  if (x = b+1 ∨ x = b+2) ∧ b+3 ≤ y ∧ y ≤ 2*b+3 then x - b
  else if (y = b+1 ∨ y = b+2) ∧ b+3 ≤ x ∧ x ≤ 2*b+3 then y - b else 0

def cl (n : Nat) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by omega)⟩

def aC (b x y : Nat) : Fin 3 := cl (x + y + ofs b x y)

def fullC (b x y : Nat) : Fin 3 :=
  if b+3 ≤ x ∧ x ≤ 2*b+3 ∧ b+3 ≤ y ∧ y ≤ 2*b+3 then cl (x + y + 2) else aC b x y

theorem cast_eq_iff (m n : Nat) : cl m = cl n ↔ m % 3 = n % 3 := by
  rw [Fin.ext_iff]; rfl

theorem cl_val (n : Nat) : (cl n).val = n % 3 := rfl

theorem cl_add (m n : Nat) : cl (m + n) = cl m + cl n := by
  apply Fin.ext; rw [Fin.val_add, cl_val, cl_val, cl_val]; omega

theorem band_iff (b x : Nat) (hx : x ≤ 3*b+6) : x % (b+3) ≤ b ↔ bnd b x := by
  unfold bnd
  rcases Nat.lt_or_ge x (b+3) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rcases Nat.lt_or_ge x (2*b+6) with h2 | h2
    · have e : x % (b+3) = x - (b+3) := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      rw [e]; omega
    · have e : x % (b+3) = x - (2*b+6) := by
        rw [Nat.mod_eq_sub_mod (by omega : b+3 ≤ x), Nat.mod_eq_sub_mod (by omega : b+3 ≤ x - (b+3)),
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [e]; omega

theorem a_proper (b x y : Nat) (h : inV b x y) :
    (inV b (x+1) y → aC b x y ≠ aC b (x+1) y) ∧ (inV b x (y+1) → aC b x y ≠ aC b x (y+1)) := by
  unfold inV bnd at *
  constructor <;> intro h' <;> unfold aC ofs <;> rw [Ne, cast_eq_iff] <;> split_ifs <;> omega

theorem a_affine (b x y : Nat) (h : inV b x y)
    (hb : (x ≤ b ∨ 2*b+6 ≤ x) ∨ (y ≤ b ∨ 2*b+6 ≤ y) ∨ (bnd b x ∧ bnd b y)) :
    (aC b x y).val = (x + y) % 3 := by
  unfold inV bnd at *
  unfold aC ofs
  rw [cl_val]
  split_ifs <;> omega

theorem a_on_J (b x y : Nat) (h : inJ b x y) : aC b x y = cl (x + y) := by
  unfold inJ at h
  unfold aC ofs
  rw [cast_eq_iff]
  split_ifs <;> omega

theorem full_on_J (b x y : Nat) (h : inJ b x y) : fullC b x y = cl (x + y + 2) := by
  unfold inJ at h
  unfold fullC
  rw [if_pos h]

theorem full_off (b x y : Nat) (h : ¬ inJ b x y) : fullC b x y = aC b x y := by
  unfold inJ at h
  unfold fullC
  rw [if_neg h]

theorem a_ne_full (b x y : Nat) (h : inJ b x y) : aC b x y ≠ fullC b x y := by
  rw [a_on_J b x y h, full_on_J b x y h, Ne, cast_eq_iff]
  omega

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

def Prp (b : Nat) (f : Nat → Nat → Fin 3) : Prop := ∀ x y, inV b x y →
    (inV b (x+1) y → f x y ≠ f (x+1) y) ∧ (inV b x (y+1) → f x y ≠ f x (y+1))

def Off (b : Nat) (f : Nat → Nat → Fin 3) : Prop :=
  ∀ x y, inV b x y → ¬ inJ b x y → f x y = aC b x y

def Ideal (b : Nat) (f : Nat → Nat → Fin 3) : Prop :=
  (∀ x y, inJ b x y → f x y = aC b x y ∨ f x y = fullC b x y) ∧
  (∀ x y x' y', inJ b x y → inJ b x' y' → x' ≤ x → y' ≤ y →
    f x y = fullC b x y → f x' y' = fullC b x' y')

def Ed (f : Nat → Nat → Fin 3) (x y : Nat) : Fin 3 := f x y - cl (x + y)

theorem diff_aux : ∀ F0 F1 C : Fin 3, F0 ≠ F1 →
    (F1 - (C+1)) - (F0 - C) = 0 ∨ (F1 - (C+1)) - (F0 - C) = 1 := by decide

theorem diff_step (F0 F1 : Fin 3) (m : Nat) (h : F0 ≠ F1) :
    (F1 - cl (m+1)) - (F0 - cl m) = 0 ∨ (F1 - cl (m+1)) - (F0 - cl m) = 1 := by
  rw [cl_add, show cl 1 = 1 from rfl]
  exact diff_aux F0 F1 (cl m) h

theorem left_val (b y : Nat) (h1 : b+3 ≤ y) (h2 : y ≤ 2*b+3) : aC b (b+2) y = cl (b+2+y+2) := by
  unfold aC ofs; rw [cast_eq_iff]; split_ifs <;> omega

theorem top_val (b x : Nat) (h1 : b+3 ≤ x) (h2 : x ≤ 2*b+3) :
    aC b x (2*b+4) = cl (x + (2*b+4)) := by
  unfold aC ofs; rw [cast_eq_iff]; split_ifs <;> omega

theorem aJ_iff (b : Nat) (f : Nat → Nat → Fin 3) (x y : Nat) (h : inJ b x y) :
    f x y = aC b x y ↔ Ed f x y = 0 := by
  rw [a_on_J b x y h, Ed, sub_eq_zero]

theorem fJ_iff (b : Nat) (f : Nat → Nat → Fin 3) (x y : Nat) (h : inJ b x y) :
    f x y = fullC b x y ↔ Ed f x y = 2 := by
  rw [full_on_J b x y h, Ed, sub_eq_iff_eq_add, cl_add, show cl 2 = 2 from rfl, add_comm]

theorem fits_char (b : Nat) (f : Nat → Nat → Fin 3) (hP : Prp b f) (hO : Off b f) : Ideal b f := by
  have hrow : ∀ i j, i ≤ b+1 → 1 ≤ j → j ≤ b+1 →
      (Ed f (b+2+(i+1)) (b+2+j) - Ed f (b+2+i) (b+2+j) = 0 ∨
        Ed f (b+2+(i+1)) (b+2+j) - Ed f (b+2+i) (b+2+j) = 1) := by
    intro i j hi hj1 hj2
    have hne := (hP (b+2+i) (b+2+j) (by unfold inV bnd; omega)).1 (by unfold inV bnd; omega)
    unfold Ed
    rw [show b+2+(i+1) = b+2+i+1 by omega, show b+2+i+1+(b+2+j) = b+2+i+(b+2+j)+1 by omega]
    exact diff_step _ _ _ hne
  have hcol : ∀ i j, 1 ≤ i → i ≤ b+1 → j ≤ b+1 →
      (Ed f (b+2+i) (b+2+(j+1)) - Ed f (b+2+i) (b+2+j) = 0 ∨
        Ed f (b+2+i) (b+2+(j+1)) - Ed f (b+2+i) (b+2+j) = 1) := by
    intro i j hi1 hi2 hj
    have hne := (hP (b+2+i) (b+2+j) (by unfold inV bnd; omega)).2 (by unfold inV bnd; omega)
    unfold Ed
    rw [show b+2+(j+1) = b+2+j+1 by omega, show b+2+i+(b+2+j+1) = b+2+i+(b+2+j)+1 by omega]
    exact diff_step _ _ _ hne
  have hleft : ∀ j, 1 ≤ j → j ≤ b+1 → Ed f (b+2+0) (b+2+j) = 2 := by
    intro j hj1 hj2
    unfold Ed
    rw [Nat.add_zero, hO (b+2) (b+2+j) (by unfold inV bnd; omega) (by unfold inJ; omega),
      left_val b (b+2+j) (by omega) (by omega), cl_add, add_sub_cancel_left]
    rfl
  have htop : ∀ i, 1 ≤ i → i ≤ b+1 → Ed f (b+2+i) (b+2+(b+2)) = 0 := by
    intro i hi1 hi2
    unfold Ed
    rw [show b+2+(b+2) = 2*b+4 by omega,
      hO (b+2+i) (2*b+4) (by unfold inV bnd; omega) (by unfold inJ; omega),
      top_val b (b+2+i) (by omega) (by omega), sub_self]
  obtain ⟨g1, g2⟩ := grid b (fun i j => Ed f (b+2+i) (b+2+j)) hrow hcol hleft htop
  constructor
  · intro x y hJ
    have hJ' := hJ
    unfold inJ at hJ'
    have h := g1 (x-(b+2)) (y-(b+2)) (by omega) (by omega) (by omega) (by omega)
    try dsimp only at h
    rw [show b+2+(x-(b+2)) = x by omega, show b+2+(y-(b+2)) = y by omega] at h
    rcases h with h | h
    · left; exact (aJ_iff b f x y hJ).2 h
    · right; exact (fJ_iff b f x y hJ).2 h
  · intro x y x' y' hJ hJ' hx hy hf
    have e1 := (fJ_iff b f x y hJ).1 hf
    have u := hJ
    have u' := hJ'
    unfold inJ at u u'
    have h := g1 (x'-(b+2)) (y'-(b+2)) (by omega) (by omega) (by omega) (by omega)
    try dsimp only at h
    rw [show b+2+(x'-(b+2)) = x' by omega, show b+2+(y'-(b+2)) = y' by omega] at h
    rcases h with h | h
    · exfalso
      have m := g2 (x'-(b+2)) (y'-(b+2)) (x-(b+2)) (y-(b+2)) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      try dsimp only at m
      rw [show b+2+(x'-(b+2)) = x' by omega, show b+2+(y'-(b+2)) = y' by omega,
        show b+2+(x-(b+2)) = x by omega, show b+2+(y-(b+2)) = y by omega] at m
      rw [m h] at e1
      exact absurd e1 (by decide)
    · exact (fJ_iff b f x' y' hJ').2 h

theorem pair_aa (b x y x2 y2 : Nat) (hadj : (x2 = x+1 ∧ y2 = y) ∨ (x2 = x ∧ y2 = y+1))
    (hV : inV b x y) (hV2 : inV b x2 y2) : aC b x y ≠ aC b x2 y2 := by
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hV2 ⊢
  · exact (a_proper b x y hV).1 hV2
  · exact (a_proper b x y hV).2 hV2

theorem pair_ff (b x y x2 y2 : Nat) (hadj : (x2 = x+1 ∧ y2 = y) ∨ (x2 = x ∧ y2 = y+1))
    (hJ : inJ b x y) (hJ2 : inJ b x2 y2) : fullC b x y ≠ fullC b x2 y2 := by
  rw [full_on_J b x y hJ, full_on_J b x2 y2 hJ2, Ne, cast_eq_iff]
  omega

theorem pair_fa (b x y x2 y2 : Nat) (hadj : (x2 = x+1 ∧ y2 = y) ∨ (x2 = x ∧ y2 = y+1))
    (hJ : inJ b x y) (hV2 : inV b x2 y2) : fullC b x y ≠ aC b x2 y2 := by
  rw [full_on_J b x y hJ]
  unfold inJ at hJ
  unfold inV bnd at hV2
  unfold aC ofs
  rw [Ne, cast_eq_iff]
  split_ifs <;> omega

theorem pair_af (b x y x2 y2 : Nat) (hadj : (x2 = x+1 ∧ y2 = y) ∨ (x2 = x ∧ y2 = y+1))
    (hV : inV b x y) (hJ : ¬ inJ b x y) (hJ2 : inJ b x2 y2) : aC b x y ≠ fullC b x2 y2 := by
  rw [full_on_J b x2 y2 hJ2]
  unfold inJ at hJ hJ2
  unfold inV bnd at hV
  unfold aC ofs
  rw [Ne, cast_eq_iff]
  split_ifs <;> omega

theorem ideal_proper (b : Nat) (g : Nat → Nat → Fin 3) (hO : Off b g) (hI : Ideal b g) : Prp b g := by
  obtain ⟨hval, hdown⟩ := hI
  have key : ∀ x y x2 y2, ((x2 = x+1 ∧ y2 = y) ∨ (x2 = x ∧ y2 = y+1)) →
      inV b x y → inV b x2 y2 → g x y ≠ g x2 y2 := by
    intro x y x2 y2 hadj hV hV2
    by_cases h1 : inJ b x y <;> by_cases h2 : inJ b x2 y2
    · rcases hval x y h1 with e1 | e1 <;> rcases hval x2 y2 h2 with e2 | e2
      · rw [e1, e2]; exact pair_aa b x y x2 y2 hadj hV hV2
      · have := hdown x2 y2 x y h2 h1 (by omega) (by omega) e2
        rw [e1] at this
        exact absurd this (a_ne_full b x y h1)
      · rw [e1, e2]; exact pair_fa b x y x2 y2 hadj h1 hV2
      · rw [e1, e2]; exact pair_ff b x y x2 y2 hadj h1 h2
    · rw [hO x2 y2 hV2 h2]
      rcases hval x y h1 with e1 | e1 <;> rw [e1]
      · exact pair_aa b x y x2 y2 hadj hV hV2
      · exact pair_fa b x y x2 y2 hadj h1 hV2
    · rw [hO x y hV h1]
      rcases hval x2 y2 h2 with e2 | e2 <;> rw [e2]
      · exact pair_aa b x y x2 y2 hadj hV hV2
      · exact pair_af b x y x2 y2 hadj hV h1 h2
    · rw [hO x y hV h1, hO x2 y2 hV2 h2]
      exact pair_aa b x y x2 y2 hadj hV hV2
  intro x y hV
  exact ⟨fun h => key x y (x+1) y (Or.inl ⟨rfl, rfl⟩) hV h,
    fun h => key x y x (y+1) (Or.inr ⟨rfl, rfl⟩) hV h⟩

theorem fits_iff (b : Nat) (f : Nat → Nat → Fin 3) (hO : Off b f) : Prp b f ↔ Ideal b f :=
  ⟨fun h => fits_char b f h hO, fun h => ideal_proper b f hO h⟩

theorem full_off_J (b : Nat) : Off b (fullC b) := fun x y _ h => full_off b x y h

theorem full_ideal (b : Nat) : Ideal b (fullC b) :=
  ⟨fun _ _ _ => Or.inr rfl, fun _ _ x' y' _ hJ' _ _ _ => rfl⟩

theorem full_prp (b : Nat) : Prp b (fullC b) := ideal_proper b _ (full_off_J b) (full_ideal b)

theorem a_prp (b : Nat) : Prp b (aC b) := fun x y h => a_proper b x y h

def wsum (st : Fin 3 → Fin 3 → Int) (f : Nat → Nat → Fin 3) (X Y : Nat) : Int :=
  ∑ i ∈ Finset.range 3, (st (f (X+i) Y) (f (X+i+1) Y) + st (f (X+3) (Y+i)) (f (X+3) (Y+i+1)) -
      st (f (X+i) (Y+3)) (f (X+i+1) (Y+3)) - st (f X (Y+i)) (f X (Y+i+1)))

theorem w00 (b : Nat) (st : Fin 3 → Fin 3 → Int) (f : Nat → Nat → Fin 3) (hO : Off b f) :
    wsum st f b b = wsum st (aC b) b b := by
  have hO' : ∀ x y, inV b x y → ¬ inJ b x y → f x y = aC b x y := hO
  have n1 : aC b (b+3) (b+2) = aC b (b+2) (b+3) := by
    unfold aC ofs; rw [cast_eq_iff]; split_ifs <;> omega
  unfold wsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, Nat.add_assoc,
    Nat.reduceAdd]
  simp (disch := first | (unfold inV bnd; omega) | (unfold inJ; omega)) only [hO']
  rw [n1]
  ring

theorem w11 (b : Nat) (st : Fin 3 → Fin 3 → Int) (f : Nat → Nat → Fin 3) (hO : Off b f) :
    wsum st f (b+3+b) (b+3+b) = wsum st (aC b) (b+3+b) (b+3+b) := by
  have hO' : ∀ x y, inV b x y → ¬ inJ b x y → f x y = aC b x y := hO
  have n1 : aC b (b+3+b+1) (b+3+b) = aC b (b+3+b) (b+3+b+1) := by
    unfold aC ofs; rw [cast_eq_iff]; split_ifs <;> omega
  unfold wsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, Nat.add_assoc,
    Nat.reduceAdd] at n1 ⊢
  simp (disch := first | (unfold inV bnd; omega) | (unfold inJ; omega)) only [hO']
  rw [n1]
  ring

theorem w01 (b : Nat) (st : Fin 3 → Fin 3 → Int) (hst : ∀ A F : Fin 3, F ≠ A → st A F + st F A = 0)
    (f : Nat → Nat → Fin 3) (hP : Prp b f) (hO : Off b f) :
    wsum st f b (b+3+b) = wsum st (aC b) b (b+3+b) := by
  have hO' : ∀ x y, inV b x y → ¬ inJ b x y → f x y = aC b x y := hO
  have n1 : aC b (b+2) (b+3+b) = aC b (b+3) (b+3+b+1) := by
    unfold aC ofs; rw [cast_eq_iff]; split_ifs <;> omega
  have hV : inV b (b+2) (b+3+b) := by unfold inV bnd; omega
  have hV' : inV b (b+2+1) (b+3+b) := by unfold inV bnd; omega
  have e1 := hO' (b+2) (b+3+b) hV (by unfold inJ; omega)
  have pF : f (b+3) (b+3+b) ≠ aC b (b+2) (b+3+b) := by
    have := (hP (b+2) (b+3+b) hV).1 hV'
    rw [e1, show b+2+1 = b+3 by omega] at this
    exact fun h => this h.symm
  have pG : aC b (b+3) (b+3+b) ≠ aC b (b+2) (b+3+b) := by
    have := (a_proper b (b+2) (b+3+b) hV).1 hV'
    rw [show b+2+1 = b+3 by omega] at this
    exact fun h => this h.symm
  have hF := hst _ _ pF
  have hG := hst _ _ pG
  rw [n1] at hF hG
  unfold wsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, Nat.add_assoc,
    Nat.reduceAdd] at n1 hF hG ⊢
  simp (disch := first | (unfold inV bnd; omega) | (unfold inJ; omega)) only [hO']
  rw [n1]
  linarith

theorem w10 (b : Nat) (st : Fin 3 → Fin 3 → Int) (hst : ∀ A F : Fin 3, F ≠ A → st A F + st F A = 0)
    (f : Nat → Nat → Fin 3) (hP : Prp b f) (hO : Off b f) :
    wsum st f (b+3+b) b = wsum st (aC b) (b+3+b) b := by
  have hO' : ∀ x y, inV b x y → ¬ inJ b x y → f x y = aC b x y := hO
  have n1 : aC b (b+3+b) (b+2) = aC b (b+3+b+1) (b+3) := by
    unfold aC ofs; rw [cast_eq_iff]; split_ifs <;> omega
  have hV : inV b (b+3+b) (b+2) := by unfold inV bnd; omega
  have hV' : inV b (b+3+b) (b+2+1) := by unfold inV bnd; omega
  have e1 := hO' (b+3+b) (b+2) hV (by unfold inJ; omega)
  have pF : f (b+3+b) (b+3) ≠ aC b (b+3+b) (b+2) := by
    have := (hP (b+3+b) (b+2) hV).2 hV'
    rw [e1, show b+2+1 = b+3 by omega] at this
    exact fun h => this h.symm
  have pG : aC b (b+3+b) (b+3) ≠ aC b (b+3+b) (b+2) := by
    have := (a_proper b (b+3+b) (b+2) hV).2 hV'
    rw [show b+2+1 = b+3 by omega] at this
    exact fun h => this h.symm
  have hF := hst _ _ pF
  have hG := hst _ _ pG
  rw [n1] at hF hG
  unfold wsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, Nat.add_assoc,
    Nat.reduceAdd] at n1 hF hG ⊢
  simp (disch := first | (unfold inV bnd; omega) | (unfold inJ; omega)) only [hO']
  rw [n1]
  linarith

theorem wind_eq (b : Nat) (st : Fin 3 → Fin 3 → Int) (hst : ∀ A F : Fin 3, F ≠ A → st A F + st F A = 0)
    (f : Nat → Nat → Fin 3) (hP : Prp b f) (hO : Off b f) (i j : Fin 2) :
    wsum st f (i.val*(b+3)+b) (j.val*(b+3)+b) = wsum st (aC b) (i.val*(b+3)+b) (j.val*(b+3)+b) := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  simp only
  interval_cases i <;> interval_cases j <;> simp only [zero_mul, zero_add, one_mul]
  · exact w00 b st f hO
  · exact w01 b st hst f hP hO
  · exact w10 b st hst f hP hO
  · exact w11 b st f hO

theorem structure_main (b : Nat) (hb : 0 < b) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s : Nat := 2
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
  let a := aC b
  let full := fullC b
  proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
     fits full ∧ (∀ v ∈ J, a v.1 v.2 ≠ full v.1 v.2) ∧
     (∀ f : C, fits f → wind f = wind a) ∧
     (∀ f : C, fits f → ∀ v ∈ J, f v.1 v.2 = a v.1 v.2 ∨ f v.1 v.2 = full v.1 v.2) ∧
     (∀ f : C, fits f → ∀ v ∈ J, ∀ w ∈ J, w.1 ≤ v.1 → w.2 ≤ v.2 →
        f v.1 v.2 = full v.1 v.2 → f w.1 w.2 = full w.1 w.2) ∧
     (∀ I : Finset (Nat × Nat), I ⊆ J →
        (∀ v ∈ I, ∀ w ∈ J, w.1 ≤ v.1 → w.2 ≤ v.2 → w ∈ I) →
        ∃ f : C, fits f ∧ ∀ v ∈ J, (f v.1 v.2 = full v.1 v.2 ↔ v ∈ I)))) := by
  intro s p D F C band border V affine proper step dx dy wind agree J a full
  have hV : ∀ v : Nat × Nat, v ∈ V ↔ inV b v.1 v.2 := by
    intro v
    simp only [V, band, D, s, p, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨by omega, by omega, ?_⟩
      rcases h3 with h3 | h3
      · left; exact (band_iff b v.1 (by omega)).1 h3
      · right; exact (band_iff b v.2 (by omega)).1 h3
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases h3 with h3 | h3
      · left; exact (band_iff b v.1 (by omega)).2 h3
      · right; exact (band_iff b v.2 (by omega)).2 h3
  have hJ : ∀ v : Nat × Nat, v ∈ J ↔ inJ b v.1 v.2 := by
    intro v
    simp only [J, Finset.mem_filter]
    rw [hV v]
    simp only [band, border, s, p]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h3, h4, h5, h6⟩
      have u1 := (band_iff b v.1 h1).1 h3
      have u2 := (band_iff b v.2 h2).1 h4
      unfold inJ; unfold bnd at u1 u2; omega
    · intro h
      unfold inJ at h
      refine ⟨⟨by omega, by omega, Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩,
        (band_iff b v.1 (by omega)).2 (by unfold bnd; omega),
        (band_iff b v.2 (by omega)).2 (by unfold bnd; omega), by omega, by omega⟩
  have hprop : ∀ f : C, proper f ↔ Prp b f := by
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
  refine ⟨(hprop a).2 (a_prp b), ?_, ?_⟩
  · intro v hv hb'
    have hv' := (hV v).1 hv
    apply a_affine b v.1 v.2 hv'
    simp only [border, band, s, p] at hb'
    rw [band_iff b v.1 hv'.1, band_iff b v.2 hv'.2.1] at hb'
    unfold bnd at hb' ⊢
    omega
  · intro fits
    have toOff : ∀ f : C, fits f → Off b f := by
      intro f hf x y hv hj
      let _i : ∀ P : Prop, Decidable P := Classical.propDecidable
      exact hf.2 (x, y) (Finset.mem_sdiff.2 ⟨(hV (x, y)).2 hv, fun h' => hj ((hJ (x, y)).1 h')⟩)
    have ofOff : ∀ f : C, Prp b f → Off b f → fits f := by
      intro f hP hO
      refine ⟨(hprop f).2 hP, ?_⟩
      intro v hv
      let _i : ∀ P : Prop, Decidable P := Classical.propDecidable
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
      exact hO v.1 v.2 ((hV v).1 h1) (fun h' => h2 ((hJ v).2 h'))
    refine ⟨ofOff full (full_prp b) (full_off_J b), ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      exact a_ne_full b v.1 v.2 ((hJ v).1 hv)
    · intro f hf
      funext a'
      show wsum step f (a'.1.val*(b+3)+b) (a'.2.val*(b+3)+b) / 6 =
        wsum step (aC b) (a'.1.val*(b+3)+b) (a'.2.val*(b+3)+b) / 6
      rw [wind_eq b step hst f ((hprop f).1 hf.1) (toOff f hf) a'.1 a'.2]
    · intro f hf v hv
      exact (fits_char b f ((hprop f).1 hf.1) (toOff f hf)).1 v.1 v.2 ((hJ v).1 hv)
    · intro f hf v hv w hw h1 h2 h3
      exact (fits_char b f ((hprop f).1 hf.1) (toOff f hf)).2 v.1 v.2 w.1 w.2
        ((hJ v).1 hv) ((hJ w).1 hw) h1 h2 h3
    · intro I hI hdown
      let g : Nat → Nat → Fin 3 := fun x y => if (x, y) ∈ I then fullC b x y else aC b x y
      have gO : Off b g := by
        intro x y hv hj
        have : (x, y) ∉ I := fun h => hj ((hJ (x, y)).1 (hI h))
        simp only [g, this, if_false]
      have gI : Ideal b g := by
        constructor
        · intro x y _
          by_cases h : (x, y) ∈ I
          · right; simp only [g, h, if_true]
          · left; simp only [g, h, if_false]
        · intro x y x' y' hj hj' hx hy hg
          have hmem : (x, y) ∈ I := by
            by_contra h
            simp only [g, h, if_false] at hg
            exact a_ne_full b x y hj hg
          have hmem' : (x', y') ∈ I := hdown (x, y) hmem (x', y') ((hJ (x', y')).2 hj') hx hy
          simp only [g, hmem', if_true]
      refine ⟨g, ofOff g (ideal_proper b g gO gI) gO, ?_⟩
      intro v hv
      by_cases h : v ∈ I
      · rw [show g v.1 v.2 = fullC b v.1 v.2 from by simp only [g, Prod.mk.eta, h, if_true]]
        exact ⟨fun _ => h, fun _ => rfl⟩
      · rw [show g v.1 v.2 = aC b v.1 v.2 from by simp only [g, Prod.mk.eta, h, if_false]]
        exact ⟨fun e => absurd e (a_ne_full b v.1 v.2 ((hJ v).1 hv)), fun e => absurd e h⟩

def Hyp (b : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) : Prop :=
  0 < b ∧
  (∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b)) ∧
  J ⊆ V ∧
  (∀ v ∈ J, a v.1 v.2 ≠ full v.1 v.2) ∧
  (∀ f, fits f → ∀ v ∈ J, f v.1 v.2 = a v.1 v.2 ∨ f v.1 v.2 = full v.1 v.2) ∧
  (∀ f, fits f → ∀ v ∈ J, ∀ w ∈ J, w.1 ≤ v.1 → w.2 ≤ v.2 →
        f v.1 v.2 = full v.1 v.2 → f w.1 w.2 = full w.1 w.2) ∧
  (∀ I : Finset (Nat × Nat), I ⊆ J →
        (∀ v ∈ I, ∀ w ∈ J, w.1 ≤ v.1 → w.2 ≤ v.2 → w ∈ I) →
        ∃ f, fits f ∧ ∀ v ∈ J, (f v.1 v.2 = full v.1 v.2 ↔ v ∈ I)) ∧
  (∀ f g, fits f → fits g → (∀ v ∈ J, f v.1 v.2 = g v.1 v.2) →
        ∀ v ∈ V, f v.1 v.2 = g v.1 v.2)

noncomputable def Spent (b : Nat) (a full f : Nat → Nat → Fin 3) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (if f (b+3) (b+3) = a (b+3) (b+3) then 0 else 1) +
    (if f (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) then 0 else 1)

def Legal (b t z : Nat) (a full : Nat → Nat → Fin 3) (bank : List (Nat × Nat))
    (f : Nat → Nat → Fin 3) (y : List (Option (Fin 3))) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  y.length = bank.length ∧
    (y.filter (fun v => decide (v = none))).length ≤ z ∧
    Spent b a full f + ((y.zip (bank.map (fun v => f v.1 v.2))).filter
      (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t

def Works (b t z : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (audit : Option (Nat × Nat)) (q : Nat) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ P : Option (Fin 3) → List (Nat × Nat),
    (∀ o, ∀ v ∈ P o, v ∈ J) ∧
    (∀ f : Nat → Nat → Fin 3, fits f →
      (P (audit.map (fun v => f v.1 v.2))).length + (if audit.isSome then 1 else 0) ≤ q) ∧
    ∀ (f g : Nat → Nat → Fin 3) (y : List (Option (Fin 3))), fits f → fits g →
      audit.map (fun v => f v.1 v.2) = audit.map (fun v => g v.1 v.2) →
      Legal b t z a full (P (audit.map (fun v => f v.1 v.2))) f y →
      Legal b t z a full (P (audit.map (fun v => g v.1 v.2))) g y →
      ∀ v ∈ V, f v.1 v.2 = g v.1 v.2

theorem lf_cons {α : Type} (p : α → Bool) (x : α) (l : List α) :
    ((x :: l).filter p).length = (l.filter p).length + (if p x = true then 1 else 0) := by
  rw [List.filter_cons]; split <;> simp

theorem elem_ineq (fx gx : Fin 3) (o : Option (Fin 3)) :
    (if @decide (fx ≠ gx) (Classical.propDecidable _) = true then 1 else 0) ≤
      (if @decide (o = none) (Classical.propDecidable _) = true then 1 else 0) +
      (if @decide ((o, fx).1 ≠ none ∧ (o, fx).1 ≠ some (o, fx).2) (Classical.propDecidable _) = true
        then 1 else 0) +
      (if @decide ((o, gx).1 ≠ none ∧ (o, gx).1 ≠ some (o, gx).2) (Classical.propDecidable _) = true
        then 1 else 0) := by
  rcases o with _ | c
  · simp only [decide_eq_true_eq]; split_ifs <;> simp_all
  · simp only [decide_eq_true_eq]; split_ifs <;> simp_all

theorem conf (F G : Nat × Nat → Fin 3) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (bank : List (Nat × Nat)) (e s1 s2 : Nat),
      (bank.filter (fun v => decide (F v ≠ G v))).length ≤ e + s1 + s2 →
      ∃ y : List (Option (Fin 3)), y.length = bank.length ∧
        (y.filter (fun v => decide (v = none))).length ≤ e ∧
        ((y.zip (bank.map F)).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ s1 ∧
        ((y.zip (bank.map G)).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ s2) := by
  intro bank
  induction bank with
  | nil => intro e s1 s2 _; exact ⟨[], rfl, by simp, by simp, by simp⟩
  | cons x rest ih =>
    intro e s1 s2 h
    rw [lf_cons] at h
    by_cases hx : F x = G x
    · rw [if_neg (by simpa using hx)] at h
      obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ih e s1 s2 (by omega)
      refine ⟨some (F x) :: y, by simp [hy1], ?_, ?_, ?_⟩
      · rw [lf_cons, if_neg (by simp)]; omega
      · rw [List.map_cons, List.zip_cons_cons, lf_cons, if_neg (by simp)]; omega
      · rw [List.map_cons, List.zip_cons_cons, lf_cons, if_neg (by simp [hx])]; omega
    · rw [if_pos (by simpa using hx)] at h
      rcases Nat.eq_zero_or_pos e with he | he
      · rcases Nat.eq_zero_or_pos s1 with hs1 | hs1
        · obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ih e s1 (s2 - 1) (by omega)
          refine ⟨some (F x) :: y, by simp [hy1], ?_, ?_, ?_⟩
          · rw [lf_cons, if_neg (by simp)]; omega
          · rw [List.map_cons, List.zip_cons_cons, lf_cons, if_neg (by simp)]; omega
          · rw [List.map_cons, List.zip_cons_cons, lf_cons]
            split <;> omega
        · obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ih e (s1 - 1) s2 (by omega)
          refine ⟨some (G x) :: y, by simp [hy1], ?_, ?_, ?_⟩
          · rw [lf_cons, if_neg (by simp)]; omega
          · rw [List.map_cons, List.zip_cons_cons, lf_cons]
            split <;> omega
          · rw [List.map_cons, List.zip_cons_cons, lf_cons, if_neg (by simp)]; omega
      · obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ih (e - 1) s1 s2 (by omega)
        refine ⟨none :: y, by simp [hy1], ?_, ?_, ?_⟩
        · rw [lf_cons]; split <;> omega
        · rw [List.map_cons, List.zip_cons_cons, lf_cons, if_neg (by simp)]; omega
        · rw [List.map_cons, List.zip_cons_cons, lf_cons, if_neg (by simp)]; omega

theorem sep (F G : Nat × Nat → Fin 3) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (bank : List (Nat × Nat)) (y : List (Option (Fin 3))), y.length = bank.length →
      (bank.filter (fun v => decide (F v ≠ G v))).length ≤
        (y.filter (fun v => decide (v = none))).length +
        ((y.zip (bank.map F)).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length +
        ((y.zip (bank.map G)).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length) := by
  intro bank
  induction bank with
  | nil => intro y _; simp
  | cons x rest ih =>
    intro y hy
    cases y with
    | nil => simp at hy
    | cons o y =>
      have h := ih y (by simpa using hy)
      have e := elem_ineq (F x) (G x) o
      rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.zip_cons_cons, lf_cons, lf_cons,
        lf_cons, lf_cons]
      omega

theorem filt_one (L : List (Nat × Nat)) (u : Nat × Nat) (p : Nat × Nat → Prop) (hu : p u) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (L.filter (fun v => decide (v = u))).length ≤ (L.filter (fun v => decide (p v))).length) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [lf_cons, lf_cons]
    by_cases hx : x = u
    · subst hx
      have d1 : @decide (x = x) (Classical.propDecidable _) = true := by simp
      have d3 : @decide (p x) (Classical.propDecidable _) = true := by simpa using hu
      rw [if_pos d1, if_pos d3]; omega
    · have d1 : ¬ @decide (x = u) (Classical.propDecidable _) = true := by simpa using hx
      rw [if_neg d1]; split <;> omega

theorem filt_two (L : List (Nat × Nat)) (u w : Nat × Nat) (huw : u ≠ w) (p : Nat × Nat → Prop)
    (hu : p u) (hw : p w) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (L.filter (fun v => decide (v = u))).length + (L.filter (fun v => decide (v = w))).length ≤
       (L.filter (fun v => decide (p v))).length) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [lf_cons, lf_cons, lf_cons]
    by_cases hx : x = u
    · subst hx
      have d1 : @decide (x = x) (Classical.propDecidable _) = true := by simp
      have d2 : ¬ @decide (x = w) (Classical.propDecidable _) = true := by simpa using huw
      have d3 : @decide (p x) (Classical.propDecidable _) = true := by simpa using hu
      rw [if_pos d1, if_neg d2, if_pos d3]; omega
    · by_cases hx' : x = w
      · subst hx'
        have d1 : ¬ @decide (x = u) (Classical.propDecidable _) = true := by simpa using hx
        have d2 : @decide (x = x) (Classical.propDecidable _) = true := by simp
        have d3 : @decide (p x) (Classical.propDecidable _) = true := by simpa using hw
        rw [if_neg d1, if_pos d2, if_pos d3]; omega
      · rw [if_neg (by simpa using hx), if_neg (by simpa using hx')]; split <;> omega

theorem sum_cnt (J : Finset (Nat × Nat)) (L : List (Nat × Nat)) (hL : ∀ v ∈ L, v ∈ J) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     ∑ u ∈ J, (L.filter (fun v => decide (v = u))).length = L.length) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx : x ∈ J := hL x (by simp)
    have ih' := ih (fun v hv => hL v (by simp [hv]))
    have e : ∀ u ∈ J, (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
        ((x :: L).filter (fun v => decide (v = u))).length) =
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
        (L.filter (fun v => decide (v = u))).length) + (if x = u then 1 else 0) := by
      intro u _
      rw [lf_cons]
      by_cases h : x = u
      · rw [if_pos (by simpa using h), if_pos h]
      · rw [if_neg (by simpa using h), if_neg h]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ih',
      Finset.sum_eq_single_of_mem x hx (fun u _ hu => if_neg (fun q => hu q.symm)), if_pos rfl]
    simp

theorem spent_le (b : Nat) (a full f : Nat → Nat → Fin 3) : Spent b a full f ≤ 2 := by
  unfold Spent; split_ifs <;> omega

theorem pair_lower (b t z : Nat) (a full f g : Nat → Nat → Fin 3) (V : Finset (Nat × Nat))
    (L : List (Nat × Nat)) (u : Nat × Nat) (huV : u ∈ V) (hfg : f u.1 u.2 ≠ g u.1 u.2)
    (hdiff : ∀ v ∈ L, v ≠ u → f v.1 v.2 = g v.1 v.2) (ht : 2 ≤ t)
    (hsep : ∀ y, Legal b t z a full L f y → Legal b t z a full L g y →
      ∀ v ∈ V, f v.1 v.2 = g v.1 v.2) :
    z + (t - Spent b a full f) + (t - Spent b a full g) + 1 ≤
      (L.filter (fun v => @decide (v = u) (Classical.propDecidable _))).length := by
  have hf2 := spent_le b a full f
  have hg2 := spent_le b a full g
  by_contra hcon
  have heq : (L.filter (fun v => @decide (f v.1 v.2 ≠ g v.1 v.2) (Classical.propDecidable _))).length =
      (L.filter (fun v => @decide (v = u) (Classical.propDecidable _))).length := by
    congr 1
    apply List.filter_congr
    intro v hv
    by_cases hvu : v = u
    · subst hvu; simp [hfg]
    · simp [hvu, hdiff v hv hvu]
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := conf (fun v => f v.1 v.2) (fun v => g v.1 v.2) L z
    (t - Spent b a full f) (t - Spent b a full g) (by
      show (L.filter (fun v => @decide (f v.1 v.2 ≠ g v.1 v.2) (Classical.propDecidable _))).length ≤ _
      omega)
  exact hfg (hsep y (by unfold Legal; exact ⟨hy1, hy2, by omega⟩)
    (by unfold Legal; exact ⟨hy1, hy2, by omega⟩) u huV)

theorem eq_a_iff (b : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (f : Nat → Nat → Fin 3)
    (hf : fits f) (x y : Nat) (hv : (x, y) ∈ J) : f x y = a x y ↔ ¬ f x y = full x y := by
  obtain ⟨_, _, _, hne, h1, _⟩ := H
  have hn : a x y ≠ full x y := hne _ hv
  constructor
  · intro h h'; exact hn (h.symm.trans h')
  · intro h
    rcases h1 f hf _ hv with h' | h'
    · exact h'
    · exact absurd h' h

theorem spent_ideal (b : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (f : Nat → Nat → Fin 3)
    (hf : fits f) (I : Finset (Nat × Nat)) (hI : ∀ v ∈ J, (f v.1 v.2 = full v.1 v.2 ↔ v ∈ I)) :
    Spent b a full f = (if (b+3, b+3) ∈ I then 1 else 0) + (if (b+3+b, b+3+b) ∈ I then 0 else 1) := by
  have H' := H
  obtain ⟨hb, hJ, _⟩ := H
  have hbot : (b+3, b+3) ∈ J := (hJ _).2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have htop : (b+3+b, b+3+b) ∈ J := (hJ _).2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  have E1 := eq_a_iff b J V a full fits H' f hf _ _ hbot
  have I1 := hI _ hbot
  have I2 := hI _ htop
  simp only at I1 I2
  unfold Spent
  by_cases c1 : (b+3, b+3) ∈ I
  · rw [if_neg (by rw [E1]; exact not_not.2 (I1.2 c1)), if_pos c1]
    by_cases c2 : (b+3+b, b+3+b) ∈ I
    · rw [if_pos (I2.2 c2), if_pos c2]
    · rw [if_neg (fun q => c2 (I2.1 q)), if_neg c2]
  · rw [if_pos (by rw [E1]; exact fun q => c1 (I1.1 q)), if_neg c1]
    by_cases c2 : (b+3+b, b+3+b) ∈ I
    · rw [if_pos (I2.2 c2), if_pos c2]
    · rw [if_neg (fun q => c2 (I2.1 q)), if_neg c2]

theorem card_J (b : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b)) :
    J.card = (b+1)^2 := by
  have hJeq : J = (Finset.Icc (b+3) (b+3+b)) ×ˢ (Finset.Icc (b+3) (b+3+b)) := by
    ext v; rw [hJ v, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; tauto
  rw [hJeq, Finset.card_product, Nat.card_Icc]
  have : b+3+b+1-(b+3) = b+1 := by omega
  rw [this]; ring

theorem req_sum (b r : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b)) (hb : 0 < b) :
    ∑ u ∈ J, (r + (if u = (b+3, b+3) then 1 else 0) + (if u = (b+3+b, b+3+b) then 1 else 0)) =
      r*(b+1)^2 + 2 := by
  have hbot : (b+3, b+3) ∈ J := (hJ _).2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have htop : (b+3+b, b+3+b) ∈ J := (hJ _).2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_J b J hJ,
    Finset.sum_eq_single_of_mem _ hbot (fun u _ hu => if_neg hu), if_pos rfl,
    Finset.sum_eq_single_of_mem _ htop (fun u _ hu => if_neg hu), if_pos rfl]
  ring

theorem none_lower (b t z q : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (hw : Works b t z J V a full fits none q) : (2*t+z-3)*(b+1)^2+2 ≤ q := by
  have H' := H
  obtain ⟨hb, hJ, hJV, hne, h1, h2, h3, h4⟩ := H
  obtain ⟨P, hPJ, hlen, hsep⟩ := hw
  have hbot : (b+3, b+3) ∈ J := (hJ _).2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have htop : (b+3+b, b+3+b) ∈ J := (hJ _).2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  have site : ∀ u ∈ J, 2*t+z-3 + (if u = (b+3, b+3) then 1 else 0) +
      (if u = (b+3+b, b+3+b) then 1 else 0) ≤
      ((P none).filter (fun v => @decide (v = u) (Classical.propDecidable _))).length := by
    intro u hu
    have hu' := (hJ u).1 hu
    obtain ⟨fm, hfm, hfmI⟩ := h3 (J.filter (fun w => w.1 ≤ u.1 ∧ w.2 ≤ u.2 ∧ w ≠ u))
      (Finset.filter_subset _ _) (by
        intro v hv w hw h1' h2'
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨hw, by omega, by omega, ?_⟩
        intro hwu
        subst hwu
        exact hv.2.2.2 (Prod.ext (by omega) (by omega)))
    obtain ⟨fp, hfp, hfpI⟩ := h3 (J.filter (fun w => w.1 ≤ u.1 ∧ w.2 ≤ u.2))
      (Finset.filter_subset _ _) (by
        intro v hv w hw h1' h2'
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨hw, by omega, by omega⟩)
    have hdiff : ∀ v ∈ P none, v ≠ u → fm v.1 v.2 = fp v.1 v.2 := by
      intro v hv hvu
      have hvJ := hPJ none v hv
      have e : (fm v.1 v.2 = full v.1 v.2 ↔ fp v.1 v.2 = full v.1 v.2) := by
        rw [hfmI v hvJ, hfpI v hvJ, Finset.mem_filter, Finset.mem_filter]; tauto
      rcases h1 fm hfm v hvJ with h | h <;> rcases h1 fp hfp v hvJ with h' | h'
      · rw [h, h']
      · exfalso; exact hne v hvJ (h.symm.trans (e.2 h'))
      · exfalso; exact hne v hvJ (h'.symm.trans (e.1 h))
      · rw [h, h']
    have hfg : fm u.1 u.2 ≠ fp u.1 u.2 := by
      have hp : fp u.1 u.2 = full u.1 u.2 := (hfpI u hu).2 (Finset.mem_filter.2 ⟨hu, le_rfl, le_rfl⟩)
      have hm : ¬ fm u.1 u.2 = full u.1 u.2 := fun q => by
        have := (hfmI u hu).1 q
        rw [Finset.mem_filter] at this
        exact this.2.2.2 rfl
      rw [hp]; exact hm
    have key := pair_lower b t z a full fm fp V (P none) u (hJV hu) hfg hdiff ht
      (fun y l1 l2 => hsep fm fp y hfm hfp rfl l1 l2)
    rw [spent_ideal b J V a full fits H' fm hfm _ hfmI,
      spent_ideal b J V a full fits H' fp hfp _ hfpI] at key
    have i2 : (b+3+b, b+3+b) ∉ J.filter (fun w => w.1 ≤ u.1 ∧ w.2 ≤ u.2 ∧ w ≠ u) := by
      rw [Finset.mem_filter]
      intro h
      exact h.2.2.2 (Prod.ext (by simp only at h ⊢; omega) (by simp only at h ⊢; omega))
    have i3 : (b+3, b+3) ∈ J.filter (fun w => w.1 ≤ u.1 ∧ w.2 ≤ u.2) :=
      Finset.mem_filter.2 ⟨hbot, by simp only; omega, by simp only; omega⟩
    rw [if_neg i2, if_pos i3] at key
    by_cases cb : u = (b+3, b+3)
    · have hnt : u ≠ (b+3+b, b+3+b) := by
        intro h; rw [cb] at h; simp only [Prod.mk.injEq] at h; omega
      have i1 : (b+3, b+3) ∉ J.filter (fun w => w.1 ≤ u.1 ∧ w.2 ≤ u.2 ∧ w ≠ u) := by
        rw [Finset.mem_filter]; intro h; exact h.2.2.2 cb.symm
      have i4 : (b+3+b, b+3+b) ∉ J.filter (fun w => w.1 ≤ u.1 ∧ w.2 ≤ u.2) := by
        rw [Finset.mem_filter]; intro h; rw [cb] at h; simp only at h; omega
      rw [if_neg i1, if_neg i4] at key
      rw [if_pos cb, if_neg hnt]; omega
    · have i1 : (b+3, b+3) ∈ J.filter (fun w => w.1 ≤ u.1 ∧ w.2 ≤ u.2 ∧ w ≠ u) :=
        Finset.mem_filter.2 ⟨hbot, by simp only; omega, by simp only; omega, fun q => cb q.symm⟩
      rw [if_pos i1] at key
      by_cases ct : u = (b+3+b, b+3+b)
      · have i4 : (b+3+b, b+3+b) ∈ J.filter (fun w => w.1 ≤ u.1 ∧ w.2 ≤ u.2) := by
          rw [ct]; exact Finset.mem_filter.2 ⟨htop, le_rfl, le_rfl⟩
        rw [if_pos i4] at key
        rw [if_neg cb, if_pos ct]; omega
      · have i4 : (b+3+b, b+3+b) ∉ J.filter (fun w => w.1 ≤ u.1 ∧ w.2 ≤ u.2) := by
          rw [Finset.mem_filter]; intro h
          exact ct (Prod.ext (by simp only at h ⊢; omega) (by simp only at h ⊢; omega))
        rw [if_neg i4] at key
        rw [if_neg cb, if_neg ct]; omega
  have hsum := sum_cnt J (P none) (hPJ none)
  have hle : (2*t+z-3)*(b+1)^2+2 ≤ (P none).length := by
    rw [← req_sum b (2*t+z-3) J hJ hb, ← hsum]
    exact Finset.sum_le_sum site
  obtain ⟨f0, hf0, _⟩ := h3 ∅ (Finset.empty_subset _) (by simp)
  have h0 := hlen f0 hf0
  simp only [Option.map_none, Option.isSome_none] at h0
  have h0' : (P none).length ≤ q := by
    revert h0; split <;> intro h0 <;> omega
  omega

theorem dec_t {p : Prop} (h : p) : @decide p (Classical.propDecidable _) = true := by simpa using h

theorem dec_f {p : Prop} (h : ¬ p) : ¬ @decide p (Classical.propDecidable _) = true := by simpa using h

theorem rep_len (l : List (Nat × Nat)) (r : Nat) : ((List.replicate r l).flatten).length = r * l.length := by
  induction r with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]; ring

theorem rep_cnt (l : List (Nat × Nat)) (u : Nat × Nat) (hu : u ∈ l) (r : Nat) :
    r ≤ (((List.replicate r l).flatten).filter (fun v => @decide (v = u) (Classical.propDecidable _))).length := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.filter_append, List.length_append]
    have : 0 < (l.filter (fun v => @decide (v = u) (Classical.propDecidable _))).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨hu, dec_t rfl⟩)
    omega

theorem upper_key (b : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (f g : Nat → Nat → Fin 3)
    (hf : fits f) (hg : fits g) (u : Nat × Nat) (hu : u ∈ J) (hfgu : f u.1 u.2 ≠ g u.1 u.2)
    (L : List (Nat × Nat)) (r : Nat) (hr : 1 ≤ r)
    (hcnt : ∀ w ∈ J, r + (if w = (b+3, b+3) then 1 else 0) + (if w = (b+3+b, b+3+b) then 1 else 0) ≤
      (L.filter (fun v => @decide (v = w) (Classical.propDecidable _))).length) :
    r + 4 ≤ (L.filter (fun v => @decide (f v.1 v.2 ≠ g v.1 v.2) (Classical.propDecidable _))).length +
      Spent b a full f + Spent b a full g := by
  obtain ⟨hb, hJ, hJV, hne, h1, h2, h3, h4⟩ := H
  have hbot : (b+3, b+3) ∈ J := (hJ _).2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have htop : (b+3+b, b+3+b) ∈ J := (hJ _).2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  have hbt : (b+3, b+3) ≠ (b+3+b, b+3+b) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have fb := h1 f hf _ hbot
  have gb := h1 g hg _ hbot
  have ft := h1 f hf _ htop
  have gt := h1 g hg _ htop
  simp only at fb gb ft gt
  have nb : a (b+3) (b+3) ≠ full (b+3) (b+3) := hne _ hbot
  have nt : a (b+3+b) (b+3+b) ≠ full (b+3+b) (b+3+b) := hne _ htop
  have downf : f (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) → f (b+3) (b+3) = full (b+3) (b+3) :=
    h2 f hf _ htop _ hbot (by simp only; omega) (by simp only; omega)
  have downg : g (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) → g (b+3) (b+3) = full (b+3) (b+3) :=
    h2 g hg _ htop _ hbot (by simp only; omega) (by simp only; omega)
  have allAf : f (b+3) (b+3) = a (b+3) (b+3) → ∀ w ∈ J, f w.1 w.2 = a w.1 w.2 := by
    intro h w hw
    have hw' := (hJ w).1 hw
    rcases h1 f hf w hw with h' | h'
    · exact h'
    · exact absurd (h.symm.trans (h2 f hf w hw _ hbot (by simp only; omega) (by simp only; omega) h')) nb
  have allAg : g (b+3) (b+3) = a (b+3) (b+3) → ∀ w ∈ J, g w.1 w.2 = a w.1 w.2 := by
    intro h w hw
    have hw' := (hJ w).1 hw
    rcases h1 g hg w hw with h' | h'
    · exact h'
    · exact absurd (h.symm.trans (h2 g hg w hw _ hbot (by simp only; omega) (by simp only; omega) h')) nb
  have allFf : f (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) → ∀ w ∈ J, f w.1 w.2 = full w.1 w.2 := by
    intro h w hw
    have hw' := (hJ w).1 hw
    exact h2 f hf _ htop w hw (by simp only; omega) (by simp only; omega) h
  have allFg : g (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) → ∀ w ∈ J, g w.1 w.2 = full w.1 w.2 := by
    intro h w hw
    have hw' := (hJ w).1 hw
    exact h2 g hg _ htop w hw (by simp only; omega) (by simp only; omega) h
  have c1 := hcnt _ hbot
  have c2 := hcnt _ htop
  rw [if_pos rfl, if_neg hbt] at c1
  rw [if_neg (Ne.symm hbt), if_pos rfl] at c2
  have cu := hcnt u hu
  by_cases eb : f (b+3) (b+3) = g (b+3) (b+3) <;> by_cases et : f (b+3+b) (b+3+b) = g (b+3+b) (b+3+b)
  · have d : (L.filter (fun v => @decide (v = u) (Classical.propDecidable _))).length ≤
        (L.filter (fun v => @decide (f v.1 v.2 ≠ g v.1 v.2) (Classical.propDecidable _))).length :=
      filt_one L u (fun v => f v.1 v.2 ≠ g v.1 v.2) hfgu
    have s1 : ¬ f (b+3) (b+3) = a (b+3) (b+3) := fun h =>
      hfgu ((allAf h u hu).trans (allAg (eb.symm.trans h) u hu).symm)
    have s2 : ¬ f (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) := fun h =>
      hfgu ((allFf h u hu).trans (allFg (et.symm.trans h) u hu).symm)
    have s3 : ¬ g (b+3) (b+3) = a (b+3) (b+3) := fun h => s1 (eb.trans h)
    have s4 : ¬ g (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) := fun h => s2 (et.trans h)
    unfold Spent
    rw [if_neg s1, if_neg s2, if_neg s3, if_neg s4]
    omega
  · have d : (L.filter (fun v => @decide (v = (b+3+b, b+3+b)) (Classical.propDecidable _))).length ≤
        (L.filter (fun v => @decide (f v.1 v.2 ≠ g v.1 v.2) (Classical.propDecidable _))).length :=
      filt_one L _ (fun v => f v.1 v.2 ≠ g v.1 v.2) et
    rcases ft with hft | hft
    · have hgt : g (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) := by
        rcases gt with h | h
        · exact absurd (hft.trans h.symm) et
        · exact h
      have hgb := downg hgt
      have hfb : f (b+3) (b+3) = full (b+3) (b+3) := eb.trans hgb
      unfold Spent
      rw [if_neg (fun q => nb (q.symm.trans hfb)), if_neg (fun q => nt (hft.symm.trans q)),
        if_neg (fun q => nb (q.symm.trans hgb)), if_pos hgt]
      omega
    · have hfb := downf hft
      have hgb : g (b+3) (b+3) = full (b+3) (b+3) := eb.symm.trans hfb
      have hgt : ¬ g (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) := fun q => et (hft.trans q.symm)
      unfold Spent
      rw [if_neg (fun q => nb (q.symm.trans hfb)), if_pos hft,
        if_neg (fun q => nb (q.symm.trans hgb)), if_neg hgt]
      omega
  · have d : (L.filter (fun v => @decide (v = (b+3, b+3)) (Classical.propDecidable _))).length ≤
        (L.filter (fun v => @decide (f v.1 v.2 ≠ g v.1 v.2) (Classical.propDecidable _))).length :=
      filt_one L _ (fun v => f v.1 v.2 ≠ g v.1 v.2) eb
    rcases fb with hfb | hfb
    · have hgb : g (b+3) (b+3) = full (b+3) (b+3) := by
        rcases gb with h | h
        · exact absurd (hfb.trans h.symm) eb
        · exact h
      have hft : ¬ f (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) := fun q => nb (hfb.symm.trans (downf q))
      have hgt : ¬ g (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) := fun q => hft (et.trans q)
      unfold Spent
      rw [if_pos hfb, if_neg hft, if_neg (fun q => nb (q.symm.trans hgb)), if_neg hgt]
      omega
    · have hgb : g (b+3) (b+3) = a (b+3) (b+3) := by
        rcases gb with h | h
        · exact h
        · exact absurd (hfb.trans h.symm) eb
      have hgt : ¬ g (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) := fun q => nb (hgb.symm.trans (downg q))
      have hft : ¬ f (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) := fun q => hgt (et.symm.trans q)
      unfold Spent
      rw [if_neg (fun q => nb (q.symm.trans hfb)), if_neg hft, if_pos hgb, if_neg hgt]
      omega
  · have d : (L.filter (fun v => @decide (v = (b+3, b+3)) (Classical.propDecidable _))).length +
        (L.filter (fun v => @decide (v = (b+3+b, b+3+b)) (Classical.propDecidable _))).length ≤
        (L.filter (fun v => @decide (f v.1 v.2 ≠ g v.1 v.2) (Classical.propDecidable _))).length :=
      filt_two L _ _ hbt (fun v => f v.1 v.2 ≠ g v.1 v.2) eb et
    have sf : 1 ≤ Spent b a full f := by
      unfold Spent
      by_cases h : f (b+3) (b+3) = a (b+3) (b+3)
      · rw [if_pos h, if_neg (fun q => nb (h.symm.trans (downf q)))] <;> omega
      · rw [if_neg h] <;> omega
    omega

theorem none_upper (b t z q : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (hq : (2*t+z-3)*(b+1)^2+2 ≤ q) : Works b t z J V a full fits none q := by
  have H' := H
  obtain ⟨hb, hJ, hJV, hne, h1, h2, h3, h4⟩ := H
  have hbot : (b+3, b+3) ∈ J := (hJ _).2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have htop : (b+3+b, b+3+b) ∈ J := (hJ _).2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  have hbt : (b+3, b+3) ≠ (b+3+b, b+3+b) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have hr : 1 ≤ 2*t+z-3 := by omega
  obtain ⟨L, hL⟩ : ∃ L : List (Nat × Nat),
      L = (List.replicate (2*t+z-3) J.toList).flatten ++ [(b+3, b+3), (b+3+b, b+3+b)] := ⟨_, rfl⟩
  have hLJ : ∀ v ∈ L, v ∈ J := by
    intro v hv
    rw [hL, List.mem_append] at hv
    rcases hv with hv | hv
    · rw [List.mem_flatten] at hv
      obtain ⟨l, hl, hvl⟩ := hv
      rw [List.mem_replicate] at hl
      rw [hl.2] at hvl
      exact Finset.mem_toList.1 hvl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h | h
      · rw [h]; exact hbot
      · rw [h]; exact htop
  have hlenL : L.length = (2*t+z-3)*(b+1)^2+2 := by
    rw [hL, List.length_append, rep_len, Finset.length_toList, card_J b J hJ]
    simp
  have hcnt : ∀ w ∈ J, (2*t+z-3) + (if w = (b+3, b+3) then 1 else 0) +
      (if w = (b+3+b, b+3+b) then 1 else 0) ≤
      (L.filter (fun v => @decide (v = w) (Classical.propDecidable _))).length := by
    intro w hw
    have hrep := rep_cnt J.toList w (Finset.mem_toList.2 hw) (2*t+z-3)
    rw [hL, List.filter_append, List.length_append, lf_cons, lf_cons, List.filter_nil, List.length_nil]
    by_cases cb : w = (b+3, b+3)
    · have ct : ¬ w = (b+3+b, b+3+b) := fun q => hbt (cb.symm.trans q)
      rw [if_pos (dec_t cb.symm), if_neg (dec_f (p := (b+3+b, b+3+b) = w) (fun q => ct q.symm)), if_pos cb, if_neg ct]
      omega
    · rw [if_neg (dec_f (p := (b+3, b+3) = w) (fun q => cb q.symm)), if_neg cb]
      by_cases ct : w = (b+3+b, b+3+b)
      · rw [if_pos (dec_t ct.symm), if_pos ct]; omega
      · rw [if_neg (dec_f (p := (b+3+b, b+3+b) = w) (fun q => ct q.symm)), if_neg ct]; omega
  refine ⟨fun _ => L, fun _ v hv => hLJ v hv, ?_, ?_⟩
  · intro f _
    simp only [Option.isSome_none]
    rw [hlenL]
    split
    · rename_i h; exact absurd h (by simp)
    · omega
  · intro f g y hf hg _ lf lg
    apply h4 f g hf hg
    intro u hu
    by_contra hfgu
    unfold Legal at lf lg
    dsimp only at lf lg
    obtain ⟨ly, ln, ls⟩ := lf
    obtain ⟨_, _, ls'⟩ := lg
    have hs : (L.filter (fun v => @decide (f v.1 v.2 ≠ g v.1 v.2) (Classical.propDecidable _))).length ≤
        (y.filter (fun v => @decide (v = none) (Classical.propDecidable _))).length +
        ((y.zip (L.map (fun v => f v.1 v.2))).filter
          (fun v => @decide (v.1 ≠ none ∧ v.1 ≠ some v.2) (Classical.propDecidable _))).length +
        ((y.zip (L.map (fun v => g v.1 v.2))).filter
          (fun v => @decide (v.1 ≠ none ∧ v.1 ≠ some v.2) (Classical.propDecidable _))).length :=
      sep (fun v => f v.1 v.2) (fun v => g v.1 v.2) L y ly
    have hk := upper_key b J V a full fits H' f g hf hg u hu hfgu L (2*t+z-3) hr hcnt
    have sf := spent_le b a full f
    have sg := spent_le b a full g
    omega

theorem half_prod (n i : Nat) (hi : i < n) : (i+1)*(n-i) ≤ (n+1)^2/4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - i - 1, by omega⟩
  have e : i + 1 + m - i = m + 1 := by omega
  rw [e]
  zify
  nlinarith [sq_nonneg ((i:Int) - m)]

theorem rect_min_c (n i j : Nat) (hi : i < n) (hj : j < n) :
    min ((i+1)*(j+1)) ((n-i)*(n-j)) ≤ (n+1)^2/4 := by
  have h1 := half_prod n i hi
  have h2 := half_prod n j hj
  by_contra hc
  replace hc := Nat.lt_of_not_le hc
  have hA : (n+1)^2/4 + 1 ≤ (i+1)*(j+1) := lt_of_lt_of_le hc (min_le_left _ _)
  have hB : (n+1)^2/4 + 1 ≤ (n-i)*(n-j) := lt_of_lt_of_le hc (min_le_right _ _)
  have e : ((i+1)*(j+1)) * ((n-i)*(n-j)) = ((i+1)*(n-i)) * ((j+1)*(n-j)) := by ring
  have p1 := Nat.mul_le_mul hA hB
  have p2 := Nat.mul_le_mul h1 h2
  rw [e] at p1
  nlinarith

theorem site_gen (b t z : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (L : List (Nat × Nat)) (hLJ : ∀ v ∈ L, v ∈ J)
    (R : Finset (Nat × Nat)) (hRJ : R ⊆ J)
    (hRd : ∀ v ∈ R, ∀ w ∈ J, w.1 ≤ v.1 → w.2 ≤ v.2 → w ∈ R)
    (u : Nat × Nat) (hu : u ∈ J) (huR : u ∉ R)
    (hsep : ∀ f g y, fits f → fits g →
      (∀ w ∈ J, (f w.1 w.2 = full w.1 w.2 ↔ (w ∈ R ∨ (w.1 ≤ u.1 ∧ w.2 ≤ u.2 ∧ w ≠ u)))) →
      (∀ w ∈ J, (g w.1 w.2 = full w.1 w.2 ↔ (w ∈ R ∨ (w.1 ≤ u.1 ∧ w.2 ≤ u.2)))) →
      Legal b t z a full L f y → Legal b t z a full L g y → ∀ v ∈ V, f v.1 v.2 = g v.1 v.2) :
    z + (t - ((if (b+3, b+3) ∈ R ∨ u ≠ (b+3, b+3) then 1 else 0) +
        (if (b+3+b, b+3+b) ∈ R then 0 else 1))) +
      (t - (1 + (if (b+3+b, b+3+b) ∈ R ∨ u = (b+3+b, b+3+b) then 0 else 1))) + 1 ≤
      (L.filter (fun v => @decide (v = u) (Classical.propDecidable _))).length := by
  have H' := H
  obtain ⟨hb, hJ, hJV, hne, h1, h2, h3, h4⟩ := H
  have hu' := (hJ u).1 hu
  have hbot : (b+3, b+3) ∈ J := (hJ _).2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have htop : (b+3+b, b+3+b) ∈ J := (hJ _).2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  obtain ⟨I1, hI1⟩ : ∃ I : Finset (Nat × Nat),
      I = R ∪ J.filter (fun w => w.1 ≤ u.1 ∧ w.2 ≤ u.2 ∧ w ≠ u) := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I : Finset (Nat × Nat),
      I = R ∪ J.filter (fun w => w.1 ≤ u.1 ∧ w.2 ≤ u.2) := ⟨_, rfl⟩
  have mem1 : ∀ w, w ∈ I1 ↔ (w ∈ R ∨ (w ∈ J ∧ w.1 ≤ u.1 ∧ w.2 ≤ u.2 ∧ w ≠ u)) := by
    intro w; rw [hI1, Finset.mem_union, Finset.mem_filter]
  have mem2 : ∀ w, w ∈ I2 ↔ (w ∈ R ∨ (w ∈ J ∧ w.1 ≤ u.1 ∧ w.2 ≤ u.2)) := by
    intro w; rw [hI2, Finset.mem_union, Finset.mem_filter]
  obtain ⟨fm, hfm, hfmI⟩ := h3 I1 (by
      intro w hw; rcases (mem1 w).1 hw with h | h
      · exact hRJ h
      · exact h.1) (by
      intro v hv w hw h1' h2'
      rw [mem1] at hv ⊢
      rcases hv with hv | hv
      · exact Or.inl (hRd v hv w hw h1' h2')
      · right
        refine ⟨hw, by omega, by omega, ?_⟩
        intro hwu
        subst hwu
        exact hv.2.2.2 (Prod.ext (by omega) (by omega)))
  obtain ⟨fp, hfp, hfpI⟩ := h3 I2 (by
      intro w hw; rcases (mem2 w).1 hw with h | h
      · exact hRJ h
      · exact h.1) (by
      intro v hv w hw h1' h2'
      rw [mem2] at hv ⊢
      rcases hv with hv | hv
      · exact Or.inl (hRd v hv w hw h1' h2')
      · exact Or.inr ⟨hw, by omega, by omega⟩)
  have hdiff : ∀ v ∈ L, v ≠ u → fm v.1 v.2 = fp v.1 v.2 := by
    intro v hv hvu
    have hvJ := hLJ v hv
    have e : (fm v.1 v.2 = full v.1 v.2 ↔ fp v.1 v.2 = full v.1 v.2) := by
      rw [hfmI v hvJ, hfpI v hvJ, mem1, mem2]; tauto
    rcases h1 fm hfm v hvJ with h | h <;> rcases h1 fp hfp v hvJ with h' | h'
    · rw [h, h']
    · exfalso; exact hne v hvJ (h.symm.trans (e.2 h'))
    · exfalso; exact hne v hvJ (h'.symm.trans (e.1 h))
    · rw [h, h']
  have hfg : fm u.1 u.2 ≠ fp u.1 u.2 := by
    have hp : fp u.1 u.2 = full u.1 u.2 := (hfpI u hu).2 ((mem2 u).2 (Or.inr ⟨hu, le_rfl, le_rfl⟩))
    have hm : ¬ fm u.1 u.2 = full u.1 u.2 := fun q => by
      rcases (mem1 u).1 ((hfmI u hu).1 q) with h | h
      · exact huR h
      · exact h.2.2.2 rfl
    rw [hp]; exact hm
  have key := pair_lower b t z a full fm fp V L u (hJV hu) hfg hdiff ht
    (fun y l1 l2 => hsep fm fp y hfm hfp
      (fun w hw => by rw [hfmI w hw, mem1]; exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr h'.2),
        fun h => h.elim Or.inl (fun h' => Or.inr ⟨hw, h'⟩)⟩)
      (fun w hw => by rw [hfpI w hw, mem2]; exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr h'.2),
        fun h => h.elim Or.inl (fun h' => Or.inr ⟨hw, h'⟩)⟩) l1 l2)
  rw [spent_ideal b J V a full fits H' fm hfm _ hfmI,
    spent_ideal b J V a full fits H' fp hfp _ hfpI] at key
  have m1 : (b+3, b+3) ∈ I1 ↔ ((b+3, b+3) ∈ R ∨ u ≠ (b+3, b+3)) := by
    rw [mem1]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (fun q => h.2.2.2 q.symm)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨hbot, by simp only; omega, by simp only; omega, fun q => h q.symm⟩
  have m2 : (b+3+b, b+3+b) ∈ I1 ↔ (b+3+b, b+3+b) ∈ R := by
    rw [mem1]
    constructor
    · rintro (h | h)
      · exact h
      · exfalso; exact h.2.2.2 (Prod.ext (by simp only at h ⊢; omega) (by simp only at h ⊢; omega))
    · exact Or.inl
  have m3 : (b+3, b+3) ∈ I2 := (mem2 _).2 (Or.inr ⟨hbot, by simp only; omega, by simp only; omega⟩)
  have m4 : (b+3+b, b+3+b) ∈ I2 ↔ ((b+3+b, b+3+b) ∈ R ∨ u = (b+3+b, b+3+b)) := by
    rw [mem2]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Prod.ext (by simp only at h ⊢; omega) (by simp only at h ⊢; omega))
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨htop, by rw [h], by rw [h]⟩
  rw [if_pos m3] at key
  by_cases c1 : (b+3, b+3) ∈ R ∨ u ≠ (b+3, b+3)
  · rw [if_pos (m1.2 c1)] at key; rw [if_pos c1]
    by_cases c2 : (b+3+b, b+3+b) ∈ R
    · rw [if_pos (m2.2 c2)] at key; rw [if_pos c2]
      by_cases c4 : (b+3+b, b+3+b) ∈ R ∨ u = (b+3+b, b+3+b)
      · rw [if_pos (m4.2 c4)] at key; rw [if_pos c4]; omega
      · rw [if_neg (fun q => c4 (m4.1 q))] at key; rw [if_neg c4]; omega
    · rw [if_neg (fun q => c2 (m2.1 q))] at key; rw [if_neg c2]
      by_cases c4 : (b+3+b, b+3+b) ∈ R ∨ u = (b+3+b, b+3+b)
      · rw [if_pos (m4.2 c4)] at key; rw [if_pos c4]; omega
      · rw [if_neg (fun q => c4 (m4.1 q))] at key; rw [if_neg c4]; omega
  · rw [if_neg (fun q => c1 (m1.1 q))] at key; rw [if_neg c1]
    by_cases c2 : (b+3+b, b+3+b) ∈ R
    · rw [if_pos (m2.2 c2)] at key; rw [if_pos c2]
      by_cases c4 : (b+3+b, b+3+b) ∈ R ∨ u = (b+3+b, b+3+b)
      · rw [if_pos (m4.2 c4)] at key; rw [if_pos c4]; omega
      · rw [if_neg (fun q => c4 (m4.1 q))] at key; rw [if_neg c4]; omega
    · rw [if_neg (fun q => c2 (m2.1 q))] at key; rw [if_neg c2]
      by_cases c4 : (b+3+b, b+3+b) ∈ R ∨ u = (b+3+b, b+3+b)
      · rw [if_pos (m4.2 c4)] at key; rw [if_pos c4]; omega
      · rw [if_neg (fun q => c4 (m4.1 q))] at key; rw [if_neg c4]; omega

theorem sum_free (r : Nat) (Fr : Finset (Nat × Nat)) (e : Nat × Nat) (he : e ∈ Fr) :
    ∑ u ∈ Fr, (r + (if u = e then 1 else 0)) = r * Fr.card + 1 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.sum_eq_single_of_mem _ he (fun u _ hu => if_neg hu), if_pos rfl]
  ring

theorem audit_lower (b t z q : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (v : Nat × Nat) (hv : v ∈ J) (hw : Works b t z J V a full fits (some v) q) :
    (2*t+z-3)*((b+1)^2-(b+1+1)^2/4)+2 ≤ q := by
  have H' := H
  obtain ⟨hb, hJ, hJV, hne, h1, h2, h3, h4⟩ := H
  obtain ⟨P, hPJ, hlen, hsep⟩ := hw
  have hv' := (hJ v).1 hv
  have hbot : (b+3, b+3) ∈ J := (hJ _).2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have htop : (b+3+b, b+3+b) ∈ J := (hJ _).2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  have cJ := card_J b J hJ
  have hm := rect_min_c (b+1) (v.1 - (b+3)) (v.2 - (b+3)) (by omega) (by omega)
  rw [show b+1 - (v.1 - (b+3)) = b+3+b+1 - v.1 by omega,
    show b+1 - (v.2 - (b+3)) = b+3+b+1 - v.2 by omega] at hm
  have cR : (J.filter (fun w => w.1 ≤ v.1 ∧ w.2 ≤ v.2)).card = (v.1 - (b+3) + 1) * (v.2 - (b+3) + 1) := by
    have e : J.filter (fun w => w.1 ≤ v.1 ∧ w.2 ≤ v.2) = (Finset.Icc (b+3) v.1) ×ˢ (Finset.Icc (b+3) v.2) := by
      ext w; rw [Finset.mem_filter, hJ w, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega
    rw [e, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    congr 1 <;> omega
  have cU : (J.filter (fun w => v.1 ≤ w.1 ∧ v.2 ≤ w.2)).card = (b+3+b+1 - v.1) * (b+3+b+1 - v.2) := by
    have e : J.filter (fun w => v.1 ≤ w.1 ∧ v.2 ≤ w.2) = (Finset.Icc v.1 (b+3+b)) ×ˢ (Finset.Icc v.2 (b+3+b)) := by
      ext w; rw [Finset.mem_filter, hJ w, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega
    rw [e, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
  have cF1 := Finset.card_filter_add_card_filter_not (s := J) (fun w : Nat × Nat => w.1 ≤ v.1 ∧ w.2 ≤ v.2)
  have cF2 := Finset.card_filter_add_card_filter_not (s := J) (fun w : Nat × Nat => v.1 ≤ w.1 ∧ v.2 ≤ w.2)
  have hsum_le : ∀ (Fr : Finset (Nat × Nat)) (L : List (Nat × Nat)), Fr ⊆ J → (∀ w ∈ L, w ∈ J) →
      ∑ u ∈ Fr, (L.filter (fun w => @decide (w = u) (Classical.propDecidable _))).length ≤ L.length := by
    intro Fr L hFr hL
    rw [← sum_cnt J L hL]
    exact Finset.sum_le_sum_of_subset hFr
  rcases le_total ((v.1 - (b+3) + 1) * (v.2 - (b+3) + 1)) ((b+3+b+1 - v.1) * (b+3+b+1 - v.2)) with hAB | hAB
  ·
    rw [min_eq_left hAB] at hm
    have hvt : (b+3+b, b+3+b) ∉ J.filter (fun w => w.1 ≤ v.1 ∧ w.2 ≤ v.2) := by
      rw [Finset.mem_filter]; intro h
      have e1 : v.1 = b+3+b := by simp only at h; omega
      have e2 : v.2 = b+3+b := by simp only at h; omega
      rw [e1, e2] at hAB
      have : b+3+b+1-(b+3+b) = 1 := by omega
      rw [this, show b+3+b-(b+3)+1 = b+1 by omega] at hAB
      nlinarith
    obtain ⟨fR, hfR, hfRI⟩ := h3 (J.filter (fun w => w.1 ≤ v.1 ∧ w.2 ≤ v.2)) (Finset.filter_subset _ _) (by
      intro x hx w hw h1' h2'
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hw, by omega, by omega⟩)
    have hfRv : fR v.1 v.2 = full v.1 v.2 := (hfRI v hv).2 (Finset.mem_filter.2 ⟨hv, le_rfl, le_rfl⟩)
    have h0 : (P (some (full v.1 v.2))).length + 1 ≤ q := by
      have h := hlen fR hfR
      rw [if_pos (show (some v).isSome = true from rfl)] at h
      rw [← hfRv]; exact h
    have site : ∀ u ∈ J.filter (fun w => ¬ (w.1 ≤ v.1 ∧ w.2 ≤ v.2)),
        2*t+z-3 + (if u = (b+3+b, b+3+b) then 1 else 0) ≤
        ((P (some (full v.1 v.2))).filter (fun w => @decide (w = u) (Classical.propDecidable _))).length := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have key := site_gen b t z J V a full fits H' ht (P (some (full v.1 v.2))) (hPJ _)
        (J.filter (fun w => w.1 ≤ v.1 ∧ w.2 ≤ v.2)) (Finset.filter_subset _ _) (by
          intro x hx w hw h1' h2'
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hw, by omega, by omega⟩) u hu.1 (by rw [Finset.mem_filter]; exact fun h => hu.2 h.2)
        (fun f g y hf hg hIf hIg l1 l2 => by
          have hfv : f v.1 v.2 = full v.1 v.2 :=
            (hIf v hv).2 (Or.inl (Finset.mem_filter.2 ⟨hv, le_rfl, le_rfl⟩))
          have hgv : g v.1 v.2 = full v.1 v.2 :=
            (hIg v hv).2 (Or.inl (Finset.mem_filter.2 ⟨hv, le_rfl, le_rfl⟩))
          exact hsep f g y hf hg (by show some (f v.1 v.2) = some (g v.1 v.2); rw [hfv, hgv])
            (by show Legal b t z a full (P (some (f v.1 v.2))) f y; rw [hfv]; exact l1)
            (by show Legal b t z a full (P (some (g v.1 v.2))) g y; rw [hgv]; exact l2))
      have hbR : (b+3, b+3) ∈ J.filter (fun w => w.1 ≤ v.1 ∧ w.2 ≤ v.2) :=
        Finset.mem_filter.2 ⟨hbot, by simp only; omega, by simp only; omega⟩
      rw [if_pos (Or.inl hbR), if_neg hvt] at key
      by_cases ct : u = (b+3+b, b+3+b)
      · rw [if_pos (Or.inr ct)] at key; rw [if_pos ct]; omega
      · rw [if_neg (fun q => q.elim hvt ct)] at key; rw [if_neg ct]; omega
    have htF : (b+3+b, b+3+b) ∈ J.filter (fun w => ¬ (w.1 ≤ v.1 ∧ w.2 ≤ v.2)) := by
      rw [Finset.mem_filter]; refine ⟨htop, fun h => hvt ?_⟩; exact Finset.mem_filter.2 ⟨htop, h⟩
    have s1 := Finset.sum_le_sum site
    rw [sum_free _ _ _ htF] at s1
    have s2 := hsum_le (J.filter (fun w => ¬ (w.1 ≤ v.1 ∧ w.2 ≤ v.2))) (P (some (full v.1 v.2)))
      (Finset.filter_subset _ _) (hPJ _)
    have hcardF : (J.filter (fun w => ¬ (w.1 ≤ v.1 ∧ w.2 ≤ v.2))).card =
        (b+1)^2 - (v.1 - (b+3) + 1) * (v.2 - (b+3) + 1) := by omega
    rw [hcardF] at s1
    have m : (2*t+z-3) * ((b+1)^2 - (b+1+1)^2/4) ≤
        (2*t+z-3) * ((b+1)^2 - (v.1 - (b+3) + 1) * (v.2 - (b+3) + 1)) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hm _)
    omega
  ·
    rw [min_eq_right hAB] at hm
    have hvb : (b+3, b+3) ∉ J.filter (fun w => v.1 ≤ w.1 ∧ v.2 ≤ w.2) := by
      rw [Finset.mem_filter]; intro h
      have e1 : v.1 = b+3 := by simp only at h; omega
      have e2 : v.2 = b+3 := by simp only at h; omega
      rw [e1, e2] at hAB
      rw [show b+3-(b+3)+1 = 1 by omega, show b+3+b+1-(b+3) = b+1 by omega] at hAB
      nlinarith
    obtain ⟨f0, hf0, hf0I⟩ := h3 ∅ (Finset.empty_subset _) (by simp)
    have hf0v : f0 v.1 v.2 = a v.1 v.2 :=
      (eq_a_iff b J V a full fits H' f0 hf0 _ _ hv).2 (fun q => by simpa using (hf0I v hv).1 q)
    have h0 : (P (some (a v.1 v.2))).length + 1 ≤ q := by
      have h := hlen f0 hf0
      rw [if_pos (show (some v).isSome = true from rfl)] at h
      rw [← hf0v]; exact h
    have site : ∀ u ∈ J.filter (fun w => ¬ (v.1 ≤ w.1 ∧ v.2 ≤ w.2)),
        2*t+z-3 + (if u = (b+3, b+3) then 1 else 0) ≤
        ((P (some (a v.1 v.2))).filter (fun w => @decide (w = u) (Classical.propDecidable _))).length := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have hu' := (hJ u).1 hu.1
      have key := site_gen b t z J V a full fits H' ht (P (some (a v.1 v.2))) (hPJ _)
        ∅ (Finset.empty_subset _) (by simp) u hu.1 (by simp)
        (fun f g y hf hg hIf hIg l1 l2 => by
          have hfv : f v.1 v.2 = a v.1 v.2 := by
            rw [eq_a_iff b J V a full fits H' f hf _ _ hv]
            intro q
            rcases (hIf v hv).1 q with h | h
            · simp at h
            · exact hu.2 ⟨h.1, h.2.1⟩
          have hgv : g v.1 v.2 = a v.1 v.2 := by
            rw [eq_a_iff b J V a full fits H' g hg _ _ hv]
            intro q
            rcases (hIg v hv).1 q with h | h
            · simp at h
            · exact hu.2 ⟨h.1, h.2⟩
          exact hsep f g y hf hg (by show some (f v.1 v.2) = some (g v.1 v.2); rw [hfv, hgv])
            (by show Legal b t z a full (P (some (f v.1 v.2))) f y; rw [hfv]; exact l1)
            (by show Legal b t z a full (P (some (g v.1 v.2))) g y; rw [hgv]; exact l2))
      have hut : u ≠ (b+3+b, b+3+b) := by
        intro h; apply hu.2; rw [h]; exact ⟨by simp only; omega, by simp only; omega⟩
      have n1 : ¬ ((b+3+b, b+3+b) ∈ (∅ : Finset (Nat × Nat))) := Finset.notMem_empty _
      have n2 : ¬ ((b+3+b, b+3+b) ∈ (∅ : Finset (Nat × Nat)) ∨ u = (b+3+b, b+3+b)) :=
        fun q => q.elim n1 hut
      rw [if_neg n1, if_neg n2] at key
      by_cases cb : u = (b+3, b+3)
      · have n3 : ¬ ((b+3, b+3) ∈ (∅ : Finset (Nat × Nat)) ∨ u ≠ (b+3, b+3)) :=
          fun q => q.elim (Finset.notMem_empty _) (fun h => h cb)
        rw [if_neg n3] at key; rw [if_pos cb]
        omega
      · have p3 : (b+3, b+3) ∈ (∅ : Finset (Nat × Nat)) ∨ u ≠ (b+3, b+3) := Or.inr cb
        rw [if_pos p3] at key; rw [if_neg cb]; omega
    have hbF : (b+3, b+3) ∈ J.filter (fun w => ¬ (v.1 ≤ w.1 ∧ v.2 ≤ w.2)) := by
      rw [Finset.mem_filter]; refine ⟨hbot, fun h => hvb ?_⟩; exact Finset.mem_filter.2 ⟨hbot, h⟩
    have s1 := Finset.sum_le_sum site
    rw [sum_free _ _ _ hbF] at s1
    have s2 := hsum_le (J.filter (fun w => ¬ (v.1 ≤ w.1 ∧ v.2 ≤ w.2))) (P (some (a v.1 v.2)))
      (Finset.filter_subset _ _) (hPJ _)
    have hcardF : (J.filter (fun w => ¬ (v.1 ≤ w.1 ∧ v.2 ≤ w.2))).card =
        (b+1)^2 - (b+3+b+1 - v.1) * (b+3+b+1 - v.2) := by omega
    rw [hcardF] at s1
    have m : (2*t+z-3) * ((b+1)^2 - (b+1+1)^2/4) ≤
        (2*t+z-3) * ((b+1)^2 - (b+3+b+1 - v.1) * (b+3+b+1 - v.2)) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hm _)
    omega

theorem cb_confuse {X : Type} (F G : X → Fin 3) (pd : X → Bool) (hpd : ∀ x, pd x = true ↔ F x ≠ G x)
    (pn : Option (Fin 3) → Bool) (hpn : ∀ v, pn v = true ↔ v = none)
    (ps : Option (Fin 3) × Fin 3 → Bool) (hps : ∀ v, ps v = true ↔ (v.1 ≠ none ∧ v.1 ≠ some v.2)) :
    ∀ (bank : List X) (e s1 s2 : Nat), (bank.filter pd).length ≤ e + s1 + s2 →
      ∃ y : List (Option (Fin 3)), y.length = bank.length ∧ (y.filter pn).length ≤ e ∧
        ((y.zip (bank.map F)).filter ps).length ≤ s1 ∧
        ((y.zip (bank.map G)).filter ps).length ≤ s2 := by
  have pn0 : pn none = true := (hpn none).mpr rfl
  have pn1 : ∀ c, pn (some c) = false := fun c => by
    cases h : pn (some c)
    · rfl
    · exact absurd ((hpn _).mp h) (by simp)
  have ps0 : ∀ c, ps (none, c) = false := fun c => by
    cases h : ps (none, c)
    · rfl
    · exact absurd ((hps _).mp h).1 (by simp)
  have ps1 : ∀ c, ps (some c, c) = false := fun c => by
    cases h : ps (some c, c)
    · rfl
    · exact absurd ((hps _).mp h).2 (by simp)
  have ps2 : ∀ c d, c ≠ d → ps (some c, d) = true := fun c d h =>
    (hps _).mpr ⟨by simp, by simpa using h⟩
  intro bank
  induction bank with
  | nil => intro e s1 s2 _; exact ⟨[], rfl, by simp, by simp, by simp⟩
  | cons x rest ih =>
    intro e s1 s2 h
    by_cases hx : F x = G x
    · have hpx : pd x = false := by
        cases h' : pd x
        · rfl
        · exact absurd hx ((hpd x).mp h')
      have h' : (rest.filter pd).length ≤ e + s1 + s2 := by
        simpa [List.filter_cons, hpx] using h
      obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ih e s1 s2 h'
      refine ⟨some (F x) :: y, by simp [hy1], ?_, ?_, ?_⟩
      · simpa [List.filter_cons, pn1] using hy2
      · simpa [List.filter_cons, ps1] using hy3
      · simpa [List.filter_cons, hx, ps1] using hy4
    · have hpx : pd x = true := (hpd x).mpr hx
      have h' : (rest.filter pd).length + 1 ≤ e + s1 + s2 := by
        simpa [List.filter_cons, hpx] using h
      rcases Nat.eq_zero_or_pos e with he | he
      · rcases Nat.eq_zero_or_pos s1 with hs1 | hs1
        · obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ih e s1 (s2 - 1) (by omega)
          refine ⟨some (F x) :: y, by simp [hy1], ?_, ?_, ?_⟩
          · simpa [List.filter_cons, pn1] using hy2
          · simpa [List.filter_cons, ps1] using hy3
          · have := ps2 _ _ hx
            simp [List.filter_cons, this]
            omega
        · obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ih e (s1 - 1) s2 (by omega)
          refine ⟨some (G x) :: y, by simp [hy1], ?_, ?_, ?_⟩
          · simpa [List.filter_cons, pn1] using hy2
          · have := ps2 _ _ (Ne.symm hx)
            simp [List.filter_cons, this]
            omega
          · simpa [List.filter_cons, ps1] using hy4
      · obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ih (e - 1) s1 s2 (by omega)
        refine ⟨none :: y, by simp [hy1], ?_, ?_, ?_⟩
        · simp [List.filter_cons, pn0]
          omega
        · simpa [List.filter_cons, ps0] using hy3
        · simpa [List.filter_cons, ps0] using hy4

theorem cb_separate {X : Type} (F G : X → Fin 3) (pd : X → Bool) (hpd : ∀ x, pd x = true ↔ F x ≠ G x)
    (pn : Option (Fin 3) → Bool) (hpn : ∀ v, pn v = true ↔ v = none)
    (ps : Option (Fin 3) × Fin 3 → Bool) (hps : ∀ v, ps v = true ↔ (v.1 ≠ none ∧ v.1 ≠ some v.2)) :
    ∀ (bank : List X) (y : List (Option (Fin 3))), y.length = bank.length →
      (bank.filter pd).length ≤ (y.filter pn).length +
        ((y.zip (bank.map F)).filter ps).length + ((y.zip (bank.map G)).filter ps).length := by
  have pn0 : pn none = true := (hpn none).mpr rfl
  have ps2 : ∀ c d, c ≠ d → ps (some c, d) = true := fun c d h =>
    (hps _).mpr ⟨by simp, by simpa using h⟩
  intro bank
  induction bank with
  | nil => intro y _; simp
  | cons x rest ih =>
    intro y hy
    cases y with
    | nil => simp at hy
    | cons o y =>
      have h := ih y (by simpa using hy)
      by_cases hx : F x = G x
      · have hpx : pd x = false := by
          cases h' : pd x
          · rfl
          · exact absurd hx ((hpd x).mp h')
        simp only [List.filter_cons, List.map_cons, List.zip_cons_cons, hpx, Bool.false_eq_true, ↓reduceIte, eq_self_iff_true]
        split_ifs <;> (try simp only [List.length_cons]) <;> omega
      · have hpx : pd x = true := (hpd x).mpr hx
        cases o with
        | none =>
          simp only [List.filter_cons, List.map_cons, List.zip_cons_cons, hpx, pn0, Bool.false_eq_true, ↓reduceIte, eq_self_iff_true]
          split_ifs <;> (try simp only [List.length_cons]) <;> omega
        | some c =>
          by_cases hc : c = F x
          · have := ps2 c (G x) (by rw [hc]; exact hx)
            simp only [List.filter_cons, List.map_cons, List.zip_cons_cons, hpx, this, Bool.false_eq_true, ↓reduceIte, eq_self_iff_true]
            split_ifs <;> (try simp only [List.length_cons]) <;> omega
          · have := ps2 c (F x) hc
            simp only [List.filter_cons, List.map_cons, List.zip_cons_cons, hpx, this, Bool.false_eq_true, ↓reduceIte, eq_self_iff_true]
            split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem cb_spent_eq (b : Nat) (a full f : Nat → Nat → Fin 3) :
    ∃ af tf : Nat, Spent b a full f = af + tf ∧ af ≤ 1 ∧ tf ≤ 1 ∧
      (af = 0 ↔ f (b+3) (b+3) = a (b+3) (b+3)) ∧
      (tf = 0 ↔ f (b+3+b) (b+3+b) = full (b+3+b) (b+3+b)) := by
  unfold Spent
  by_cases h1 : f (b+3) (b+3) = a (b+3) (b+3) <;>
    by_cases h2 : f (b+3+b) (b+3+b) = full (b+3+b) (b+3+b)
  · exact ⟨0, 0, by simp [h1, h2], by omega, by omega, by simp [h1], by simp [h2]⟩
  · exact ⟨0, 1, by simp [h1, h2], by omega, by omega, by simp [h1], by simp [h2]⟩
  · exact ⟨1, 0, by simp [h1, h2], by omega, by omega, by simp [h1], by simp [h2]⟩
  · exact ⟨1, 1, by simp [h1, h2], by omega, by omega, by simp [h1], by simp [h2]⟩

theorem cb_spent_le (b : Nat) (a full f : Nat → Nat → Fin 3) : Spent b a full f ≤ 2 := by
  obtain ⟨af, tf, h, h1, h2, -, -⟩ := cb_spent_eq b a full f
  omega

theorem cb_site (b t z : Nat) (a full : Nat → Nat → Fin 3) (L : List (Nat × Nat))
    (V : Finset (Nat × Nat)) (f g : Nat → Nat → Fin 3) (u : Nat × Nat) (huV : u ∈ V)
    (hu : f u.1 u.2 ≠ g u.1 u.2) (hrest : ∀ v ∈ L, v ≠ u → f v.1 v.2 = g v.1 v.2)
    (hsf : Spent b a full f ≤ t) (hsg : Spent b a full g ≤ t)
    (hd : ∀ y, Legal b t z a full L f y → Legal b t z a full L g y →
      ∀ v ∈ V, f v.1 v.2 = g v.1 v.2) :
    z + 2*t + 1 ≤ L.count u + Spent b a full f + Spent b a full g := by
  by_contra hcon
  have hcnt : (L.filter (fun v => decide (f v.1 v.2 ≠ g v.1 v.2))).length = L.count u := by
    rw [List.count, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro v hv
    by_cases e : v = u
    · subst e; simp [hu]
    · have := hrest v hv e
      simp [this, e]
  obtain ⟨y, h1, h2, h3, h4⟩ := cb_confuse (fun v => f v.1 v.2) (fun v => g v.1 v.2)
    (fun v => decide (f v.1 v.2 ≠ g v.1 v.2)) (fun x => decide_eq_true_iff)
    (fun v => @decide (v = none) (Classical.propDecidable _))
    (fun v => @decide_eq_true_iff _ (Classical.propDecidable _))
    (fun v => @decide (v.1 ≠ none ∧ v.1 ≠ some v.2) (Classical.propDecidable _))
    (fun v => @decide_eq_true_iff _ (Classical.propDecidable _)) L z (t - Spent b a full f) (t - Spent b a full g)
    (by rw [hcnt]; omega)
  have hl1 : Legal b t z a full L f y := by
    unfold Legal
    exact ⟨h1, h2, by omega⟩
  have hl2 : Legal b t z a full L g y := by
    unfold Legal
    exact ⟨h1, h2, by omega⟩
  exact hu (hd y hl1 hl2 u huV)

theorem cb_sep (b t z : Nat) (a full : Nat → Nat → Fin 3) (L : List (Nat × Nat))
    (f g : Nat → Nat → Fin 3) (y : List (Option (Fin 3)))
    (hl1 : Legal b t z a full L f y) (hl2 : Legal b t z a full L g y) :
    (L.filter (fun v => decide (f v.1 v.2 ≠ g v.1 v.2))).length + Spent b a full f +
      Spent b a full g ≤ z + 2*t := by
  unfold Legal at hl1 hl2
  obtain ⟨e1, e2, e3⟩ := hl1
  obtain ⟨-, -, e4⟩ := hl2
  have := cb_separate (fun v => f v.1 v.2) (fun v => g v.1 v.2)
    (fun v => decide (f v.1 v.2 ≠ g v.1 v.2)) (fun x => decide_eq_true_iff)
    (fun v => @decide (v = none) (Classical.propDecidable _))
    (fun v => @decide_eq_true_iff _ (Classical.propDecidable _))
    (fun v => @decide (v.1 ≠ none ∧ v.1 ≠ some v.2) (Classical.propDecidable _))
    (fun v => @decide_eq_true_iff _ (Classical.propDecidable _)) L y e1
  omega

theorem cb_sum_count (L : List (Nat × Nat)) (Fr : Finset (Nat × Nat)) :
    ∑ w ∈ Fr, L.count w ≤ L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons]
    have : ∑ w ∈ Fr, (if (x == w) = true then 1 else 0) ≤ 1 := by
      simp only [beq_iff_eq]
      rw [Finset.sum_ite_eq]
      split_ifs <;> omega
    omega

theorem cb_sum_lower (r : Nat) (c : Nat × Nat → Nat) (Fr : Finset (Nat × Nat)) (x0 x1 : Nat × Nat)
    (hx : x0 ≠ x1) (hc : ∀ w ∈ Fr, r ≤ c w) (e0 e1 : Nat) (he0 : e0 ≤ 1) (he1 : e1 ≤ 1)
    (h0 : e0 = 1 → x0 ∈ Fr ∧ r + 1 ≤ c x0) (h1 : e1 = 1 → x1 ∈ Fr ∧ r + 1 ≤ c x1) :
    r * Fr.card + e0 + e1 ≤ ∑ w ∈ Fr, c w := by
  have hsplit : ∑ w ∈ Fr, c w = ∑ w ∈ Fr, r + ∑ w ∈ Fr, (c w - r) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    have := hc w hw
    omega
  rw [hsplit, Finset.sum_const, smul_eq_mul, mul_comm]
  have key : e0 + e1 ≤ ∑ w ∈ Fr, (c w - r) := by
    rcases Nat.lt_or_ge e0 1 with a0 | a0 <;> rcases Nat.lt_or_ge e1 1 with a1 | a1
    · omega
    · obtain ⟨m1, k1⟩ := h1 (by omega)
      have := Finset.single_le_sum (f := fun w => c w - r) (fun i _ => Nat.zero_le _) m1
      omega
    · obtain ⟨m0, k0⟩ := h0 (by omega)
      have := Finset.single_le_sum (f := fun w => c w - r) (fun i _ => Nat.zero_le _) m0
      omega
    · obtain ⟨m0, k0⟩ := h0 (by omega)
      obtain ⟨m1, k1⟩ := h1 (by omega)
      have hsub : ({x0, x1} : Finset (Nat × Nat)) ⊆ Fr := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact m0
        · exact m1
      have := Finset.sum_le_sum_of_subset (f := fun w => c w - r) hsub
      rw [Finset.sum_pair hx] at this
      omega
  omega

noncomputable def cbBank (Fr : Finset (Nat × Nat)) (m : Nat × Nat → Nat) : List (Nat × Nat) :=
  Fr.toList.flatMap (fun w => List.replicate (m w) w)

theorem cb_bank_mem (Fr : Finset (Nat × Nat)) (m : Nat × Nat → Nat) (v : Nat × Nat)
    (hv : v ∈ cbBank Fr m) : v ∈ Fr := by
  unfold cbBank at hv
  simp only [List.mem_flatMap, List.mem_replicate, Finset.mem_toList] at hv
  obtain ⟨w, hw, -, rfl⟩ := hv
  exact hw

theorem cb_bank_filter (Fr : Finset (Nat × Nat)) (m : Nat × Nat → Nat) (P : Nat × Nat → Bool) :
    ((cbBank Fr m).filter P).length = ∑ w ∈ Fr, (if P w = true then m w else 0) := by
  unfold cbBank
  rw [List.filter_flatMap, List.length_flatMap, ← Finset.sum_map_toList]
  congr 1
  apply List.map_congr_left
  intro w _
  rw [List.filter_replicate]
  split_ifs <;> simp

theorem cb_bank_len (Fr : Finset (Nat × Nat)) (m : Nat × Nat → Nat) :
    (cbBank Fr m).length = ∑ w ∈ Fr, m w := by
  have := cb_bank_filter Fr m (fun _ => true)
  simpa using this

theorem cb_bank_ge1 (Fr : Finset (Nat × Nat)) (m : Nat × Nat → Nat) (P : Nat × Nat → Bool)
    (w : Nat × Nat) (hw : w ∈ Fr) (hP : P w = true) : m w ≤ ((cbBank Fr m).filter P).length := by
  rw [cb_bank_filter]
  have := Finset.single_le_sum (f := fun w => if P w = true then m w else 0)
    (fun i _ => Nat.zero_le _) hw
  simpa [hP] using this

theorem cb_bank_ge2 (Fr : Finset (Nat × Nat)) (m : Nat × Nat → Nat) (P : Nat × Nat → Bool)
    (w1 w2 : Nat × Nat) (hne : w1 ≠ w2) (hw1 : w1 ∈ Fr) (hw2 : w2 ∈ Fr) (hP1 : P w1 = true)
    (hP2 : P w2 = true) : m w1 + m w2 ≤ ((cbBank Fr m).filter P).length := by
  rw [cb_bank_filter]
  have hsub : ({w1, w2} : Finset (Nat × Nat)) ⊆ Fr := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hw1
    · exact hw2
  have := Finset.sum_le_sum_of_subset (f := fun w => if P w = true then m w else 0) hsub
  rw [Finset.sum_pair hne] at this
  simpa [hP1, hP2] using this

def cbM (b r : Nat) (w : Nat × Nat) : Nat :=
  r + (if w = (b+3, b+3) then 1 else 0) + (if w = (b+3+b, b+3+b) then 1 else 0)

theorem cb_sumM (b r : Nat) (Fr : Finset (Nat × Nat)) :
    ∑ w ∈ Fr, cbM b r w = r * Fr.card + (if (b+3, b+3) ∈ Fr then 1 else 0) +
      (if (b+3+b, b+3+b) ∈ Fr then 1 else 0) := by
  unfold cbM
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
    Finset.sum_ite_eq', Finset.sum_ite_eq']

theorem rect_attain (b : Nat) :
    ((b+1)/2+1)*(b/2+1) = (b+2)^2/4 ∧ (b+1-(b+1)/2)*(b+1-b/2) = (b+2)^2/4 := by
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have e1 : (k+k+1)/2 = k := by omega
    have e2 : (k+k)/2 = k := by omega
    have e3 : (k+k+2)^2 = 4*((k+1)*(k+1)) := by ring
    rw [e1, e2, e3, show k+k+1-k = k+1 by omega]
    generalize (k+1)*(k+1) = X
    omega
  · have e1 : (2*k+1+1)/2 = k+1 := by omega
    have e2 : (2*k+1)/2 = k := by omega
    have e3 : (2*k+1+2)^2 = 4*((k+2)*(k+1)) + 1 := by ring
    rw [e1, e2, e3, show 2*k+1+1-(k+1) = k+1 by omega, show 2*k+1+1-k = k+2 by omega,
      show k+1+1 = k+2 by omega, Nat.mul_comm (k+1) (k+2)]
    generalize (k+2)*(k+1) = X
    omega

theorem rect_le (b i j : Nat) (hi : i ≤ b) (hj : j ≤ b) :
    (i+1)*(j+1) ≤ (b+2)^2/4 ∨ (b+1-i)*(b+1-j) ≤ (b+2)^2/4 := by
  obtain ⟨i2, hi2⟩ : ∃ i2, i2 = b+1-i := ⟨_, rfl⟩
  obtain ⟨j2, hj2⟩ : ∃ j2, j2 = b+1-j := ⟨_, rfl⟩
  rw [← hi2, ← hj2]
  have si : i + 1 + i2 = b + 2 := by omega
  have sj : j + 1 + j2 = b + 2 := by omega
  have hu : 4*((i+1)*i2) ≤ (b+2)^2 := by
    rw [← si]; zify; nlinarith [sq_nonneg ((i:ℤ)+1-i2)]
  have hw : 4*((j+1)*j2) ≤ (b+2)^2 := by
    rw [← sj]; zify; nlinarith [sq_nonneg ((j:ℤ)+1-j2)]
  generalize (b+2)^2 = S at hu hw ⊢
  by_contra hcon
  push_neg at hcon
  obtain ⟨c1, c2⟩ := hcon
  have hu' : (i+1)*i2 ≤ S/4 := by
    generalize (i+1)*i2 = U at hu ⊢; omega
  have hw' : (j+1)*j2 ≤ S/4 := by
    generalize (j+1)*j2 = U at hw ⊢; omega
  have l1 : (S/4+1)*(S/4+1) ≤ (i+1)*(j+1)*(i2*j2) := Nat.mul_le_mul c1 c2
  have l2 : ((i+1)*i2)*((j+1)*j2) ≤ (S/4)*(S/4) := Nat.mul_le_mul hu' hw'
  have e : (i+1)*(j+1)*(i2*j2) = ((i+1)*i2)*((j+1)*j2) := by ring
  rw [e] at l1
  have := le_trans l1 l2
  nlinarith

theorem card_box (b : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (x0 x1 y0 y1 : Nat) (hx0 : b+3 ≤ x0) (hx1 : x1 ≤ b+3+b) (hy0 : b+3 ≤ y0) (hy1 : y1 ≤ b+3+b) :
    (J.filter (fun w => x0 ≤ w.1 ∧ w.1 ≤ x1 ∧ y0 ≤ w.2 ∧ w.2 ≤ y1)).card = (x1+1-x0)*(y1+1-y0) := by
  have : J.filter (fun w => x0 ≤ w.1 ∧ w.1 ≤ x1 ∧ y0 ≤ w.2 ∧ w.2 ≤ y1) =
      (Finset.Icc x0 x1) ×ˢ (Finset.Icc y0 y1) := by
    ext w
    rw [Finset.mem_filter, hJ, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    omega
  rw [this, Finset.card_product, Nat.card_Icc, Nat.card_Icc]

theorem rect_min (n i j : Nat) (hi : i < n) (hj : j < n) :
    min ((i+1)*(j+1)) ((n-i)*(n-j)) ≤ (n+1)^2/4 := by
  have h := rect_le (n-1) i j (by omega) (by omega)
  rw [show n-1+2 = n+1 by omega, show n-1+1-i = n-i by omega, show n-1+1-j = n-j by omega] at h
  rcases h with h | h
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) h

theorem audit_upper (b t z q : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (hq : (2*t+z-3)*((b+1)^2-(b+1+1)^2/4)+2 ≤ q) :
    ∃ v ∈ J, Works b t z J V a full fits (some v) q := by
  obtain ⟨hb, hJ, _, hne, h1, h2, _, h4⟩ := H
  obtain ⟨r, hr⟩ : ∃ r, r = 2*t+z-3 := ⟨_, rfl⟩
  rw [← hr, show (b+1)^2 = (b+1)*(b+1) by ring, show b+1+1 = b+2 by omega] at hq
  obtain ⟨X, hX⟩ : ∃ X, X = b+3+(b+1)/2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = b+3+b/2 := ⟨_, rfl⟩
  have hv0 : (X, Y) ∈ J := (hJ _).2 ⟨by omega, by omega, by omega, by omega⟩
  have hbot : (b+3, b+3) ∈ J := (hJ _).2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have htop : (b+3+b, b+3+b) ∈ J := (hJ _).2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  obtain ⟨FrP, hFrP⟩ : ∃ F : Finset (Nat × Nat),
      F = J.filter (fun w => ¬ (b+3 ≤ w.1 ∧ w.1 ≤ X ∧ b+3 ≤ w.2 ∧ w.2 ≤ Y)) := ⟨_, rfl⟩
  obtain ⟨FrN, hFrN⟩ : ∃ F : Finset (Nat × Nat),
      F = J.filter (fun w => ¬ (X ≤ w.1 ∧ w.1 ≤ b+3+b ∧ Y ≤ w.2 ∧ w.2 ≤ b+3+b)) := ⟨_, rfl⟩
  have cardJ : J.card = (b+1)*(b+1) := by
    have := card_box b J hJ (b+3) (b+3+b) (b+3) (b+3+b) le_rfl le_rfl le_rfl le_rfl
    rw [Finset.filter_true_of_mem (fun w hw => (hJ w).1 hw)] at this
    rw [this, show b+3+b+1-(b+3) = b+1 by omega]
  have cardP : FrP.card = (b+1)*(b+1) - (b+2)^2/4 := by
    have hsplit : (J.filter (fun w : Nat × Nat => b+3 ≤ w.1 ∧ w.1 ≤ X ∧ b+3 ≤ w.2 ∧ w.2 ≤ Y)).card
        + FrP.card = J.card := by
      rw [hFrP]; exact Finset.card_filter_add_card_filter_not _
    have hlow := card_box b J hJ (b+3) X (b+3) Y le_rfl (by omega) le_rfl (by omega)
    rw [show X+1-(b+3) = (b+1)/2+1 by omega, show Y+1-(b+3) = b/2+1 by omega,
      (rect_attain b).1] at hlow
    rw [hlow, cardJ] at hsplit
    omega
  have cardN : FrN.card = (b+1)*(b+1) - (b+2)^2/4 := by
    have hsplit : (J.filter (fun w : Nat × Nat => X ≤ w.1 ∧ w.1 ≤ b+3+b ∧ Y ≤ w.2 ∧ w.2 ≤ b+3+b)).card
        + FrN.card = J.card := by
      rw [hFrN]; exact Finset.card_filter_add_card_filter_not _
    have hup := card_box b J hJ X (b+3+b) Y (b+3+b) (by omega) le_rfl (by omega) le_rfl
    rw [show b+3+b+1-X = b+1-(b+1)/2 by omega, show b+3+b+1-Y = b+1-b/2 by omega,
      (rect_attain b).2] at hup
    rw [hup, cardJ] at hsplit
    omega
  have botP : (b+3, b+3) ∉ FrP := by
    rw [hFrP, Finset.mem_filter]
    exact fun h => h.2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have topP : (b+3+b, b+3+b) ∈ FrP := by
    rw [hFrP, Finset.mem_filter]
    exact ⟨htop, fun h => by have := h.2.2.2; omega⟩
  have botN : (b+3, b+3) ∈ FrN := by
    rw [hFrN, Finset.mem_filter]
    exact ⟨hbot, fun h => by have := h.1; omega⟩
  have topN : (b+3+b, b+3+b) ∉ FrN := by
    rw [hFrN, Finset.mem_filter]
    exact fun h => h.2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Option (Fin 3) → List (Nat × Nat), P = fun o =>
      if o = some (full X Y) then cbBank FrP (cbM b r) else cbBank FrN (cbM b r) := ⟨_, rfl⟩
  have hPpos : P (some (full X Y)) = cbBank FrP (cbM b r) := by rw [hP]; simp
  have hPneg : ∀ c, c ≠ full X Y → P (some c) = cbBank FrN (cbM b r) := by
    intro c hc; rw [hP]; simp [hc]
  have hcm : ∀ u, r ≤ cbM b r u := by intro u; unfold cbM; split_ifs <;> omega
  have hcbot : cbM b r (b+3, b+3) = r + 1 := by
    unfold cbM; simp only [Prod.mk.injEq]; split_ifs <;> omega
  have hctop : cbM b r (b+3+b, b+3+b) = r + 1 := by
    unfold cbM; simp only [Prod.mk.injEq]; split_ifs <;> omega
  have allF : ∀ h : Nat → Nat → Fin 3, fits h → h (b+3+b) (b+3+b) = full (b+3+b) (b+3+b) →
      ∀ u ∈ J, h u.1 u.2 = full u.1 u.2 := by
    intro h hh e u hu
    have hu' := (hJ u).1 hu
    exact h2 h hh (b+3+b, b+3+b) htop u hu (hu'.2.1 : u.1 ≤ b+3+b) (hu'.2.2.2 : u.2 ≤ b+3+b) e
  have allA : ∀ h : Nat → Nat → Fin 3, fits h → h (b+3) (b+3) = a (b+3) (b+3) →
      ∀ u ∈ J, h u.1 u.2 = a u.1 u.2 := by
    intro h hh e u hu
    have hu' := (hJ u).1 hu
    rcases h1 h hh u hu with e1 | e1
    · exact e1
    · exfalso
      have e2 : h (b+3) (b+3) = full (b+3) (b+3) :=
        h2 h hh u hu (b+3, b+3) hbot (hu'.1 : b+3 ≤ u.1) (hu'.2.2.1 : b+3 ≤ u.2) e1
      exact hne _ hbot (e.symm.trans e2)
  refine ⟨(X, Y), hv0, ?_⟩
  unfold Works
  refine ⟨P, ?_, ?_, ?_⟩
  · intro o w hw
    rw [hP] at hw
    simp only at hw
    split_ifs at hw
    · have := cb_bank_mem _ _ _ hw
      rw [hFrP] at this
      exact (Finset.mem_filter.1 this).1
    · have := cb_bank_mem _ _ _ hw
      rw [hFrN] at this
      exact (Finset.mem_filter.1 this).1
  · intro f _
    simp only [Option.map_some, Option.isSome_some]
    by_cases hpos : f X Y = full X Y
    · rw [hpos, hPpos, cb_bank_len, cb_sumM, if_neg botP, if_pos topP, cardP]
      generalize r * ((b+1)*(b+1) - (b+2)^2/4) = K at hq ⊢
      split_ifs <;> omega
    · rw [hPneg _ hpos, cb_bank_len, cb_sumM, if_pos botN, if_neg topN, cardN]
      generalize r * ((b+1)*(b+1) - (b+2)^2/4) = K at hq ⊢
      split_ifs <;> omega
  · intro f g y hf hg hobs hl1 hl2
    simp only [Option.map_some, Option.some.injEq] at hobs hl1 hl2
    rw [← hobs] at hl2
    apply h4 f g hf hg
    intro w hw
    by_contra hfg
    have sep := cb_sep b t z a full _ f g y hl1 hl2
    obtain ⟨af, tf, hsf, af1, tf1, haf, htf⟩ := cb_spent_eq b a full f
    obtain ⟨ag, tg, hsg, ag1, tg1, hag, htg⟩ := cb_spent_eq b a full g
    have hcw := hcm w
    by_cases hpos : f X Y = full X Y
    · have hposg : g X Y = full X Y := hobs ▸ hpos
      rw [hpos, hPpos] at sep
      have lowf : ∀ u ∈ J, u.1 ≤ X → u.2 ≤ Y → f u.1 u.2 = full u.1 u.2 :=
        fun u hu e1 e2 => h2 f hf (X, Y) hv0 u hu e1 e2 hpos
      have lowg : ∀ u ∈ J, u.1 ≤ X → u.2 ≤ Y → g u.1 u.2 = full u.1 u.2 :=
        fun u hu e1 e2 => h2 g hg (X, Y) hv0 u hu e1 e2 hposg
      have afv : af = 1 := by
        have e : f (b+3) (b+3) ≠ a (b+3) (b+3) := by
          rw [lowf (b+3, b+3) hbot (by omega) (by omega)]; exact (hne _ hbot).symm
        have := mt haf.1 e; omega
      have agv : ag = 1 := by
        have e : g (b+3) (b+3) ≠ a (b+3) (b+3) := by
          rw [lowg (b+3, b+3) hbot (by omega) (by omega)]; exact (hne _ hbot).symm
        have := mt hag.1 e; omega
      have hwP : w ∈ FrP := by
        rw [hFrP, Finset.mem_filter]
        exact ⟨hw, fun hb' => hfg (by rw [lowf w hw hb'.2.1 hb'.2.2.2, lowg w hw hb'.2.1 hb'.2.2.2])⟩
      have cw := cb_bank_ge1 FrP (cbM b r) (fun v => decide (f v.1 v.2 ≠ g v.1 v.2)) w hwP
        (decide_eq_true hfg)
      rcases Nat.eq_zero_or_pos tf with tf0 | tf0 <;> rcases Nat.eq_zero_or_pos tg with tg0 | tg0
      · exact hfg ((allF f hf (htf.1 tf0) w hw).trans (allF g hg (htg.1 tg0) w hw).symm)
      · have ef := htf.1 tf0
        have eg : g (b+3+b) (b+3+b) ≠ full (b+3+b) (b+3+b) := fun e => by have := htg.2 e; omega
        have ct := cb_bank_ge1 FrP (cbM b r) (fun v => decide (f v.1 v.2 ≠ g v.1 v.2)) _ topP
          (decide_eq_true (by rw [ef]; exact fun e => eg e.symm))
        rw [hctop] at ct
        omega
      · have eg := htg.1 tg0
        have ef : f (b+3+b) (b+3+b) ≠ full (b+3+b) (b+3+b) := fun e => by have := htf.2 e; omega
        have ct := cb_bank_ge1 FrP (cbM b r) (fun v => decide (f v.1 v.2 ≠ g v.1 v.2)) _ topP
          (decide_eq_true (by rw [eg]; exact ef))
        rw [hctop] at ct
        omega
      · omega
    · have hposg : g X Y ≠ full X Y := hobs ▸ hpos
      rw [hPneg _ hpos] at sep
      have upf : ∀ u ∈ J, X ≤ u.1 → Y ≤ u.2 → f u.1 u.2 = a u.1 u.2 := by
        intro u hu e1 e2
        rcases h1 f hf u hu with e | e
        · exact e
        · exact absurd (h2 f hf u hu (X, Y) hv0 e1 e2 e) hpos
      have upg : ∀ u ∈ J, X ≤ u.1 → Y ≤ u.2 → g u.1 u.2 = a u.1 u.2 := by
        intro u hu e1 e2
        rcases h1 g hg u hu with e | e
        · exact e
        · exact absurd (h2 g hg u hu (X, Y) hv0 e1 e2 e) hposg
      have tfv : tf = 1 := by
        have e : f (b+3+b) (b+3+b) ≠ full (b+3+b) (b+3+b) := by
          rw [upf (b+3+b, b+3+b) htop (by omega) (by omega)]; exact hne _ htop
        have := mt htf.1 e; omega
      have tgv : tg = 1 := by
        have e : g (b+3+b) (b+3+b) ≠ full (b+3+b) (b+3+b) := by
          rw [upg (b+3+b, b+3+b) htop (by omega) (by omega)]; exact hne _ htop
        have := mt htg.1 e; omega
      have hwN : w ∈ FrN := by
        rw [hFrN, Finset.mem_filter]
        exact ⟨hw, fun hb' => hfg (by rw [upf w hw hb'.1 hb'.2.2.1, upg w hw hb'.1 hb'.2.2.1])⟩
      have cw := cb_bank_ge1 FrN (cbM b r) (fun v => decide (f v.1 v.2 ≠ g v.1 v.2)) w hwN
        (decide_eq_true hfg)
      rcases Nat.eq_zero_or_pos af with af0 | af0 <;> rcases Nat.eq_zero_or_pos ag with ag0 | ag0
      · exact hfg ((allA f hf (haf.1 af0) w hw).trans (allA g hg (hag.1 ag0) w hw).symm)
      · have ef := haf.1 af0
        have eg : g (b+3) (b+3) ≠ a (b+3) (b+3) := fun e => by have := hag.2 e; omega
        have ct := cb_bank_ge1 FrN (cbM b r) (fun v => decide (f v.1 v.2 ≠ g v.1 v.2)) _ botN
          (decide_eq_true (by rw [ef]; exact fun e => eg e.symm))
        rw [hcbot] at ct
        omega
      · have eg := hag.1 ag0
        have ef : f (b+3) (b+3) ≠ a (b+3) (b+3) := fun e => by have := haf.2 e; omega
        have ct := cb_bank_ge1 FrN (cbM b r) (fun v => decide (f v.1 v.2 ≠ g v.1 v.2)) _ botN
          (decide_eq_true (by rw [eg]; exact ef))
        rw [hcbot] at ct
        omega
      · omega

theorem modlem (b x : Nat) :
    (x % (b+3) ≤ b ∧ ¬ (x ≤ b ∨ 2*(b+3) ≤ x)) ↔ (b+3 ≤ x ∧ x ≤ b+3+b) := by
  rcases Nat.lt_or_ge x (b+3) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rcases Nat.lt_or_ge x (2*(b+3)) with h' | h'
    · have : x % (b+3) = x - (b+3) := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      rw [this]; omega
    · omega

def Works2 (b t z : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (u v : Nat × Nat) (q : Nat) : Prop :=
  ∃ P : Fin 3 × Fin 3 → List (Nat × Nat),
    (∀ o, ∀ w ∈ P o, w ∈ J) ∧
    (∀ f : Nat → Nat → Fin 3, fits f → 2 + (P (f u.1 u.2, f v.1 v.2)).length ≤ q) ∧
    ∀ (f g : Nat → Nat → Fin 3) (y : List (Option (Fin 3))), fits f → fits g →
      (f u.1 u.2, f v.1 v.2) = (g u.1 u.2, g v.1 v.2) →
      Legal b t z a full (P (f u.1 u.2, f v.1 v.2)) f y →
      Legal b t z a full (P (g u.1 u.2, g v.1 v.2)) g y →
      ∀ w ∈ V, f w.1 w.2 = g w.1 w.2

def cst (b r : Nat) (Fr : Finset (Nat × Nat)) : Nat :=
  r * Fr.card + (if (b+3, b+3) ∈ Fr then 1 else 0) + (if (b+3+b, b+3+b) ∈ Fr then 1 else 0)

def Dn (J : Finset (Nat × Nat)) (u : Nat × Nat) : Finset (Nat × Nat) :=
  J.filter (fun w => w.1 ≤ u.1 ∧ w.2 ≤ u.2)

def Up (J : Finset (Nat × Nat)) (u : Nat × Nat) : Finset (Nat × Nat) :=
  J.filter (fun w => u.1 ≤ w.1 ∧ u.2 ≤ w.2)

theorem mem_Dn (J : Finset (Nat × Nat)) (u w : Nat × Nat) :
    w ∈ Dn J u ↔ (w ∈ J ∧ w.1 ≤ u.1 ∧ w.2 ≤ u.2) := by
  unfold Dn; exact Finset.mem_filter

theorem mem_Up (J : Finset (Nat × Nat)) (u w : Nat × Nat) :
    w ∈ Up J u ↔ (w ∈ J ∧ u.1 ≤ w.1 ∧ u.2 ≤ w.2) := by
  unfold Up; exact Finset.mem_filter

theorem bank_len (b r : Nat) (Fr : Finset (Nat × Nat)) :
    (cbBank Fr (cbM b r)).length = cst b r Fr := by
  rw [cb_bank_len, cb_sumM]; rfl

theorem mem_FR (J R O : Finset (Nat × Nat)) (x : Nat × Nat) :
    x ∈ (J \ R) \ O ↔ (x ∈ J ∧ x ∉ R ∧ x ∉ O) := by
  simp only [Finset.mem_sdiff]; tauto

theorem gen_lower (b t z : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (L : List (Nat × Nat)) (hLJ : ∀ w ∈ L, w ∈ J)
    (R O : Finset (Nat × Nat)) (hRJ : R ⊆ J) (hOJ : O ⊆ J)
    (hRd : ∀ v ∈ R, ∀ w ∈ J, w.1 ≤ v.1 → w.2 ≤ v.2 → w ∈ R)
    (hOu : ∀ v ∈ O, ∀ w ∈ J, v.1 ≤ w.1 → v.2 ≤ w.2 → w ∈ O)
    (hdisj : ∀ x ∈ R, x ∉ O)
    (hsep : ∀ f g y, fits f → fits g →
      (∀ w ∈ R, f w.1 w.2 = full w.1 w.2) → (∀ w ∈ O, f w.1 w.2 ≠ full w.1 w.2) →
      (∀ w ∈ R, g w.1 w.2 = full w.1 w.2) → (∀ w ∈ O, g w.1 w.2 ≠ full w.1 w.2) →
      Legal b t z a full L f y → Legal b t z a full L g y → ∀ v ∈ V, f v.1 v.2 = g v.1 v.2) :
    cst b (2*t+z-3) ((J \ R) \ O) ≤ L.length := by
  have H' := H
  obtain ⟨hb, hJ, hJV, hne, h1, h2, h3, h4⟩ := H
  have site : ∀ w ∈ (J \ R) \ O, cbM b (2*t+z-3) w ≤
      (L.filter (fun v => @decide (v = w) (Classical.propDecidable _))).length := by
    intro w hw
    obtain ⟨hwJ, hwR, hwO⟩ := (mem_FR J R O w).1 hw
    have hw' := (hJ w).1 hwJ
    have key := site_gen b t z J V a full fits H' ht L hLJ R hRJ hRd w hwJ hwR
      (fun f g y hf hg hIf hIg l1 l2 => by
        apply hsep f g y hf hg
        · intro x hx; exact (hIf x (hRJ hx)).2 (Or.inl hx)
        · intro x hx hfx
          rcases (hIf x (hOJ hx)).1 hfx with h | h
          · exact hdisj x h hx
          · exact hwO (hOu x hx w hwJ h.1 h.2.1)
        · intro x hx; exact (hIg x (hRJ hx)).2 (Or.inl hx)
        · intro x hx hgx
          rcases (hIg x (hOJ hx)).1 hgx with h | h
          · exact hdisj x h hx
          · exact hwO (hOu x hx w hwJ h.1 h.2)
        · exact l1
        · exact l2)
    have htR : (b+3+b, b+3+b) ∉ R := fun h =>
      hwR (hRd _ h w hwJ (by simp only; omega) (by simp only; omega))
    rw [if_neg htR] at key
    unfold cbM
    by_cases cb : w = (b+3, b+3)
    · have ct : w ≠ (b+3+b, b+3+b) := by
        rw [cb]; intro h; simp only [Prod.mk.injEq] at h; omega
      have n1 : ¬ ((b+3, b+3) ∈ R ∨ w ≠ (b+3, b+3)) :=
        fun q => q.elim (fun h => hwR (cb ▸ h)) (fun h => h cb)
      have n2 : ¬ ((b+3+b, b+3+b) ∈ R ∨ w = (b+3+b, b+3+b)) := fun q => q.elim htR ct
      rw [if_neg n1, if_neg n2] at key
      rw [if_pos cb, if_neg ct]; omega
    · have p1 : (b+3, b+3) ∈ R ∨ w ≠ (b+3, b+3) := Or.inr cb
      rw [if_pos p1] at key
      rw [if_neg cb]
      by_cases ct : w = (b+3+b, b+3+b)
      · rw [if_pos (Or.inr ct)] at key; rw [if_pos ct]; omega
      · rw [if_neg (fun q => q.elim htR ct)] at key; rw [if_neg ct]; omega
  have s1 := Finset.sum_le_sum site
  rw [cb_sumM] at s1
  have s2 : ∑ w ∈ (J \ R) \ O,
      (L.filter (fun v => @decide (v = w) (Classical.propDecidable _))).length ≤ L.length := by
    rw [← sum_cnt J L hLJ]
    exact Finset.sum_le_sum_of_subset (fun w hw => ((mem_FR J R O w).1 hw).1)
  unfold cst
  omega

theorem gen_up_aux (b t z : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (R O : Finset (Nat × Nat))
    (f g : Nat → Nat → Fin 3) (y : List (Option (Fin 3))) (hf : fits f) (hg : fits g)
    (hfO : ∀ w ∈ O, f w.1 w.2 ≠ full w.1 w.2)
    (hgR : ∀ w ∈ R, g w.1 w.2 = full w.1 w.2)
    (hl1 : Legal b t z a full (cbBank ((J \ R) \ O) (cbM b (2*t+z-3))) f y)
    (hl2 : Legal b t z a full (cbBank ((J \ R) \ O) (cbM b (2*t+z-3))) g y)
    (w : Nat × Nat) (hw : w ∈ J) (hfw : f w.1 w.2 = full w.1 w.2)
    (hgw : g w.1 w.2 ≠ full w.1 w.2) : False := by
  obtain ⟨hb, hJ, hJV, hne, h1, h2, h3, h4⟩ := H
  have hbot : (b+3, b+3) ∈ J := (hJ _).2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have htop : (b+3+b, b+3+b) ∈ J := (hJ _).2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  have hw' := (hJ w).1 hw
  have inF : ∀ x ∈ J, f x.1 x.2 = full x.1 x.2 → g x.1 x.2 ≠ full x.1 x.2 →
      x ∈ (J \ R) \ O := by
    intro x hx e1 e2
    exact (mem_FR J R O x).2 ⟨hx, fun h => e2 (hgR x h), fun h => hfO x h e1⟩
  have dne : ∀ x : Nat × Nat, f x.1 x.2 = full x.1 x.2 → g x.1 x.2 ≠ full x.1 x.2 →
      f x.1 x.2 ≠ g x.1 x.2 := by
    intro x e1 e2 e3; exact e2 (e3 ▸ e1)
  have sep := cb_sep b t z a full _ f g y hl1 hl2
  obtain ⟨af, tf, hsf, af1, tf1, haf, htf⟩ := cb_spent_eq b a full f
  obtain ⟨ag, tg, hsg, ag1, tg1, hag, htg⟩ := cb_spent_eq b a full g
  have fbot : f (b+3) (b+3) = full (b+3) (b+3) :=
    h2 f hf w hw (b+3, b+3) hbot hw'.1 hw'.2.2.1 hfw
  have gtop : g (b+3+b) (b+3+b) ≠ full (b+3+b) (b+3+b) := fun e =>
    hgw (h2 g hg (b+3+b, b+3+b) htop w hw hw'.2.1 hw'.2.2.2 e)
  have afv : af = 1 := by
    have e : f (b+3) (b+3) ≠ a (b+3) (b+3) := by rw [fbot]; exact (hne _ hbot).symm
    have := mt haf.1 e; omega
  have tgv : tg = 1 := by
    have := mt htg.1 gtop; omega
  have cw := cb_bank_ge1 _ (cbM b (2*t+z-3)) (fun v => decide (f v.1 v.2 ≠ g v.1 v.2)) w
    (inF w hw hfw hgw) (decide_eq_true (dne w hfw hgw))
  have hcm : 2*t+z-3 ≤ cbM b (2*t+z-3) w := by unfold cbM; split_ifs <;> omega
  have hcbot : cbM b (2*t+z-3) (b+3, b+3) = 2*t+z-3 + 1 := by
    unfold cbM; simp only [Prod.mk.injEq]; split_ifs <;> omega
  have hctop : cbM b (2*t+z-3) (b+3+b, b+3+b) = 2*t+z-3 + 1 := by
    unfold cbM; simp only [Prod.mk.injEq]; split_ifs <;> omega
  rcases Nat.eq_zero_or_pos tf with tf0 | tf0 <;> rcases Nat.eq_zero_or_pos ag with ag0 | ag0
  · have ftop := htf.1 tf0
    have gbot : g (b+3) (b+3) ≠ full (b+3) (b+3) := by
      rw [hag.1 ag0]; exact hne _ hbot
    have c2 := cb_bank_ge2 _ (cbM b (2*t+z-3)) (fun v => decide (f v.1 v.2 ≠ g v.1 v.2))
      (b+3, b+3) (b+3+b, b+3+b) (by simp only [ne_eq, Prod.mk.injEq]; omega)
      (inF _ hbot fbot gbot) (inF _ htop ftop gtop)
      (decide_eq_true (dne (b+3, b+3) fbot gbot)) (decide_eq_true (dne (b+3+b, b+3+b) ftop gtop))
    rw [hcbot, hctop] at c2
    omega
  · have ftop := htf.1 tf0
    have c1 := cb_bank_ge1 _ (cbM b (2*t+z-3)) (fun v => decide (f v.1 v.2 ≠ g v.1 v.2))
      (b+3+b, b+3+b) (inF _ htop ftop gtop) (decide_eq_true (dne (b+3+b, b+3+b) ftop gtop))
    rw [hctop] at c1
    omega
  · have gbot : g (b+3) (b+3) ≠ full (b+3) (b+3) := by
      rw [hag.1 ag0]; exact hne _ hbot
    have c1 := cb_bank_ge1 _ (cbM b (2*t+z-3)) (fun v => decide (f v.1 v.2 ≠ g v.1 v.2))
      (b+3, b+3) (inF _ hbot fbot gbot) (decide_eq_true (dne (b+3, b+3) fbot gbot))
    rw [hcbot] at c1
    omega
  · omega

theorem gen_upper (b t z : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (R O : Finset (Nat × Nat))
    (f g : Nat → Nat → Fin 3) (y : List (Option (Fin 3))) (hf : fits f) (hg : fits g)
    (hfR : ∀ w ∈ R, f w.1 w.2 = full w.1 w.2) (hfO : ∀ w ∈ O, f w.1 w.2 ≠ full w.1 w.2)
    (hgR : ∀ w ∈ R, g w.1 w.2 = full w.1 w.2) (hgO : ∀ w ∈ O, g w.1 w.2 ≠ full w.1 w.2)
    (hl1 : Legal b t z a full (cbBank ((J \ R) \ O) (cbM b (2*t+z-3))) f y)
    (hl2 : Legal b t z a full (cbBank ((J \ R) \ O) (cbM b (2*t+z-3))) g y) :
    ∀ v ∈ V, f v.1 v.2 = g v.1 v.2 := by
  have H' := H
  obtain ⟨hb, hJ, hJV, hne, h1, h2, h3, h4⟩ := H
  apply h4 f g hf hg
  intro w hw
  by_contra hfg
  by_cases e : f w.1 w.2 = full w.1 w.2
  · exact gen_up_aux b t z J V a full fits H' ht R O f g y hf hg hfO hgR hl1 hl2 w hw e
      (fun e' => hfg (e.trans e'.symm))
  · have e2 : g w.1 w.2 = full w.1 w.2 := by
      rcases h1 g hg w hw with h | h
      · exfalso; apply hfg
        rcases h1 f hf w hw with h' | h'
        · rw [h, h']
        · exact absurd h' e
      · exact h
    exact gen_up_aux b t z J V a full fits H' ht R O g f y hg hf hgO hfR hl2 hl1 w hw e2 e

theorem branch_lower (b t z q : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (u v : Nat × Nat) (hw : Works2 b t z J V a full fits u v q)
    (R O : Finset (Nat × Nat)) (hRJ : R ⊆ J) (hOJ : O ⊆ J)
    (hRd : ∀ x ∈ R, ∀ w ∈ J, w.1 ≤ x.1 → w.2 ≤ x.2 → w ∈ R)
    (hOu : ∀ x ∈ O, ∀ w ∈ J, x.1 ≤ w.1 → x.2 ≤ w.2 → w ∈ O)
    (hdisj : ∀ x ∈ R, x ∉ O) (o : Fin 3 × Fin 3)
    (hobs : ∀ f, fits f → (∀ w ∈ R, f w.1 w.2 = full w.1 w.2) →
      (∀ w ∈ O, f w.1 w.2 ≠ full w.1 w.2) → (f u.1 u.2, f v.1 v.2) = o) :
    2 + cst b (2*t+z-3) ((J \ R) \ O) ≤ q := by
  have H' := H
  obtain ⟨hb, hJ, hJV, hne, h1, h2, h3, h4⟩ := H
  obtain ⟨P, hPJ, hlen, hsep⟩ := hw
  obtain ⟨f0, hf0, hf0I⟩ := h3 R hRJ hRd
  have hf0o : (f0 u.1 u.2, f0 v.1 v.2) = o := hobs f0 hf0
    (fun w hw => (hf0I w (hRJ hw)).2 hw)
    (fun w hw e => hdisj w ((hf0I w (hOJ hw)).1 e) hw)
  have hl := hlen f0 hf0
  rw [hf0o] at hl
  have key := gen_lower b t z J V a full fits H' ht (P o) (hPJ o) R O hRJ hOJ hRd hOu hdisj
    (fun f g y hf hg hfR hfO hgR hgO l1 l2 => by
      have ef := hobs f hf hfR hfO
      have eg := hobs g hg hgR hgO
      exact hsep f g y hf hg (ef.trans eg.symm) (by rw [ef]; exact l1) (by rw [eg]; exact l2))
  omega

theorem Dn_sub (J : Finset (Nat × Nat)) (u : Nat × Nat) : Dn J u ⊆ J := by
  intro w hw; exact ((mem_Dn J u w).1 hw).1

theorem Up_sub (J : Finset (Nat × Nat)) (u : Nat × Nat) : Up J u ⊆ J := by
  intro w hw; exact ((mem_Up J u w).1 hw).1

theorem Dn_down (J : Finset (Nat × Nat)) (u : Nat × Nat) :
    ∀ x ∈ Dn J u, ∀ w ∈ J, w.1 ≤ x.1 → w.2 ≤ x.2 → w ∈ Dn J u := by
  intro x hx w hw e1 e2
  have := (mem_Dn J u x).1 hx
  exact (mem_Dn J u w).2 ⟨hw, by omega, by omega⟩

theorem Up_up (J : Finset (Nat × Nat)) (u : Nat × Nat) :
    ∀ x ∈ Up J u, ∀ w ∈ J, x.1 ≤ w.1 → x.2 ≤ w.2 → w ∈ Up J u := by
  intro x hx w hw e1 e2
  have := (mem_Up J u x).1 hx
  exact (mem_Up J u w).2 ⟨hw, by omega, by omega⟩

theorem DnDn_down (J : Finset (Nat × Nat)) (u v : Nat × Nat) :
    ∀ x ∈ Dn J u ∪ Dn J v, ∀ w ∈ J, w.1 ≤ x.1 → w.2 ≤ x.2 → w ∈ Dn J u ∪ Dn J v := by
  intro x hx w hw e1 e2
  rcases Finset.mem_union.1 hx with h | h
  · exact Finset.mem_union.2 (Or.inl (Dn_down J u x h w hw e1 e2))
  · exact Finset.mem_union.2 (Or.inr (Dn_down J v x h w hw e1 e2))

theorem UpUp_up (J : Finset (Nat × Nat)) (u v : Nat × Nat) :
    ∀ x ∈ Up J u ∪ Up J v, ∀ w ∈ J, x.1 ≤ w.1 → x.2 ≤ w.2 → w ∈ Up J u ∪ Up J v := by
  intro x hx w hw e1 e2
  rcases Finset.mem_union.1 hx with h | h
  · exact Finset.mem_union.2 (Or.inl (Up_up J u x h w hw e1 e2))
  · exact Finset.mem_union.2 (Or.inr (Up_up J v x h w hw e1 e2))

theorem DnUp_disj (J : Finset (Nat × Nat)) (u v : Nat × Nat) (h : ¬ (v.1 ≤ u.1 ∧ v.2 ≤ u.2)) :
    ∀ x ∈ Dn J u, x ∉ Up J v := by
  intro x hx hx'
  have a1 := (mem_Dn J u x).1 hx
  have a2 := (mem_Up J v x).1 hx'
  exact h ⟨by omega, by omega⟩

theorem works2_iff (b t z q : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (u v : Nat × Nat) (hu : u ∈ J) (hv : v ∈ J) :
    Works2 b t z J V a full fits u v q ↔
      (2 + cst b (2*t+z-3) ((J \ (Dn J u ∪ Dn J v)) \ ∅) ≤ q ∧
       2 + cst b (2*t+z-3) ((J \ ∅) \ (Up J u ∪ Up J v)) ≤ q ∧
       (¬ (v.1 ≤ u.1 ∧ v.2 ≤ u.2) → 2 + cst b (2*t+z-3) ((J \ Dn J u) \ Up J v) ≤ q) ∧
       (¬ (u.1 ≤ v.1 ∧ u.2 ≤ v.2) → 2 + cst b (2*t+z-3) ((J \ Dn J v) \ Up J u) ≤ q)) := by
  have H' := H
  obtain ⟨hb, hJ, hJV, hne, h1, h2, h3, h4⟩ := H
  have uDn : u ∈ Dn J u := (mem_Dn J u u).2 ⟨hu, le_rfl, le_rfl⟩
  have vDn : v ∈ Dn J v := (mem_Dn J v v).2 ⟨hv, le_rfl, le_rfl⟩
  have uUp : u ∈ Up J u := (mem_Up J u u).2 ⟨hu, le_rfl, le_rfl⟩
  have vUp : v ∈ Up J v := (mem_Up J v v).2 ⟨hv, le_rfl, le_rfl⟩
  have toA : ∀ f, fits f → ∀ x ∈ J, f x.1 x.2 ≠ full x.1 x.2 → f x.1 x.2 = a x.1 x.2 := by
    intro f hf x hx e
    rcases h1 f hf x hx with h | h
    · exact h
    · exact absurd h e
  have e0 : ∀ x : Nat × Nat, x ∉ (∅ : Finset (Nat × Nat)) := fun x => Finset.notMem_empty x
  constructor
  · intro hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact branch_lower b t z q J V a full fits H' ht u v hw (Dn J u ∪ Dn J v) ∅
        (Finset.union_subset (Dn_sub J u) (Dn_sub J v)) (Finset.empty_subset _)
        (DnDn_down J u v) (fun x hx => absurd hx (e0 x)) (fun x _ => e0 x)
        (full u.1 u.2, full v.1 v.2)
        (fun f _ hfR _ => by
          rw [hfR u (Finset.mem_union.2 (Or.inl uDn)), hfR v (Finset.mem_union.2 (Or.inr vDn))])
    · exact branch_lower b t z q J V a full fits H' ht u v hw ∅ (Up J u ∪ Up J v)
        (Finset.empty_subset _) (Finset.union_subset (Up_sub J u) (Up_sub J v))
        (fun x hx => absurd hx (e0 x)) (UpUp_up J u v) (fun x hx => absurd hx (e0 x))
        (a u.1 u.2, a v.1 v.2)
        (fun f hf _ hfO => by
          rw [toA f hf u hu (hfO u (Finset.mem_union.2 (Or.inl uUp))),
            toA f hf v hv (hfO v (Finset.mem_union.2 (Or.inr vUp)))])
    · intro hvu
      exact branch_lower b t z q J V a full fits H' ht u v hw (Dn J u) (Up J v)
        (Dn_sub J u) (Up_sub J v) (Dn_down J u) (Up_up J v) (DnUp_disj J u v hvu)
        (full u.1 u.2, a v.1 v.2)
        (fun f hf hfR hfO => by rw [hfR u uDn, toA f hf v hv (hfO v vUp)])
    · intro huv
      exact branch_lower b t z q J V a full fits H' ht u v hw (Dn J v) (Up J u)
        (Dn_sub J v) (Up_sub J u) (Dn_down J v) (Up_up J u) (DnUp_disj J v u huv)
        (a u.1 u.2, full v.1 v.2)
        (fun f hf hfR hfO => by rw [hfR v vDn, toA f hf u hu (hfO u uUp)])
  · rintro ⟨c1, c2, c3, c4⟩
    obtain ⟨P, hP⟩ : ∃ P : Fin 3 × Fin 3 → List (Nat × Nat), P = fun o =>
        if o.1 = full u.1 u.2 then
          (if o.2 = full v.1 v.2 then cbBank ((J \ (Dn J u ∪ Dn J v)) \ ∅) (cbM b (2*t+z-3))
           else cbBank ((J \ Dn J u) \ Up J v) (cbM b (2*t+z-3)))
        else
          (if o.2 = full v.1 v.2 then cbBank ((J \ Dn J v) \ Up J u) (cbM b (2*t+z-3))
           else cbBank ((J \ ∅) \ (Up J u ∪ Up J v)) (cbM b (2*t+z-3))) := ⟨_, rfl⟩
    have hP1 : ∀ c d : Fin 3, c = full u.1 u.2 → d = full v.1 v.2 →
        P (c, d) = cbBank ((J \ (Dn J u ∪ Dn J v)) \ ∅) (cbM b (2*t+z-3)) := by
      intro c d hc hd; rw [hP]; dsimp only; rw [if_pos hc, if_pos hd]
    have hP3 : ∀ c d : Fin 3, c = full u.1 u.2 → d ≠ full v.1 v.2 →
        P (c, d) = cbBank ((J \ Dn J u) \ Up J v) (cbM b (2*t+z-3)) := by
      intro c d hc hd; rw [hP]; dsimp only; rw [if_pos hc, if_neg hd]
    have hP4 : ∀ c d : Fin 3, c ≠ full u.1 u.2 → d = full v.1 v.2 →
        P (c, d) = cbBank ((J \ Dn J v) \ Up J u) (cbM b (2*t+z-3)) := by
      intro c d hc hd; rw [hP]; dsimp only; rw [if_neg hc, if_pos hd]
    have hP2 : ∀ c d : Fin 3, c ≠ full u.1 u.2 → d ≠ full v.1 v.2 →
        P (c, d) = cbBank ((J \ ∅) \ (Up J u ∪ Up J v)) (cbM b (2*t+z-3)) := by
      intro c d hc hd; rw [hP]; dsimp only; rw [if_neg hc, if_neg hd]
    have dnF : ∀ f, fits f → ∀ x ∈ J, f x.1 x.2 = full x.1 x.2 →
        ∀ w ∈ Dn J x, f w.1 w.2 = full w.1 w.2 := by
      intro f hf x hx e w hw
      have := (mem_Dn J x w).1 hw
      exact h2 f hf x hx w this.1 this.2.1 this.2.2 e
    have upN : ∀ f, fits f → ∀ x ∈ J, f x.1 x.2 ≠ full x.1 x.2 →
        ∀ w ∈ Up J x, f w.1 w.2 ≠ full w.1 w.2 := by
      intro f hf x hx e w hw e'
      have := (mem_Up J x w).1 hw
      exact e (h2 f hf w this.1 x hx this.2.1 this.2.2 e')
    have dn2 : ∀ f, fits f → f u.1 u.2 = full u.1 u.2 → f v.1 v.2 = full v.1 v.2 →
        ∀ w ∈ Dn J u ∪ Dn J v, f w.1 w.2 = full w.1 w.2 := by
      intro f hf eu ev w hw
      rcases Finset.mem_union.1 hw with h | h
      · exact dnF f hf u hu eu w h
      · exact dnF f hf v hv ev w h
    have up2 : ∀ f, fits f → f u.1 u.2 ≠ full u.1 u.2 → f v.1 v.2 ≠ full v.1 v.2 →
        ∀ w ∈ Up J u ∪ Up J v, f w.1 w.2 ≠ full w.1 w.2 := by
      intro f hf eu ev w hw
      rcases Finset.mem_union.1 hw with h | h
      · exact upN f hf u hu eu w h
      · exact upN f hf v hv ev w h
    unfold Works2
    refine ⟨P, ?_, ?_, ?_⟩
    · intro o w hw
      rw [hP] at hw
      dsimp only at hw
      split_ifs at hw
      · exact ((mem_FR _ _ _ w).1 (cb_bank_mem _ _ _ hw)).1
      · exact ((mem_FR _ _ _ w).1 (cb_bank_mem _ _ _ hw)).1
      · exact ((mem_FR _ _ _ w).1 (cb_bank_mem _ _ _ hw)).1
      · exact ((mem_FR _ _ _ w).1 (cb_bank_mem _ _ _ hw)).1
    · intro f hf
      by_cases eu : f u.1 u.2 = full u.1 u.2 <;> by_cases ev : f v.1 v.2 = full v.1 v.2
      · rw [hP1 _ _ eu ev, bank_len]; exact c1
      · rw [hP3 _ _ eu ev, bank_len]
        exact c3 (fun h => ev (h2 f hf u hu v hv h.1 h.2 eu))
      · rw [hP4 _ _ eu ev, bank_len]
        exact c4 (fun h => eu (h2 f hf v hv u hu h.1 h.2 ev))
      · rw [hP2 _ _ eu ev, bank_len]; exact c2
    · intro f g y hf hg hobs l1 l2
      simp only [Prod.mk.injEq] at hobs
      obtain ⟨ou, ov⟩ := hobs
      by_cases eu : f u.1 u.2 = full u.1 u.2 <;> by_cases ev : f v.1 v.2 = full v.1 v.2
      · have gu : g u.1 u.2 = full u.1 u.2 := ou.symm.trans eu
        have gv : g v.1 v.2 = full v.1 v.2 := ov.symm.trans ev
        rw [hP1 _ _ eu ev] at l1
        rw [hP1 _ _ gu gv] at l2
        exact gen_upper b t z J V a full fits H' ht _ _ f g y hf hg (dn2 f hf eu ev)
          (fun x hx => absurd hx (e0 x)) (dn2 g hg gu gv) (fun x hx => absurd hx (e0 x)) l1 l2
      · have gu : g u.1 u.2 = full u.1 u.2 := ou.symm.trans eu
        have gv : g v.1 v.2 ≠ full v.1 v.2 := fun e => ev (ov.trans e)
        rw [hP3 _ _ eu ev] at l1
        rw [hP3 _ _ gu gv] at l2
        exact gen_upper b t z J V a full fits H' ht _ _ f g y hf hg (dnF f hf u hu eu)
          (upN f hf v hv ev) (dnF g hg u hu gu) (upN g hg v hv gv) l1 l2
      · have gu : g u.1 u.2 ≠ full u.1 u.2 := fun e => eu (ou.trans e)
        have gv : g v.1 v.2 = full v.1 v.2 := ov.symm.trans ev
        rw [hP4 _ _ eu ev] at l1
        rw [hP4 _ _ gu gv] at l2
        exact gen_upper b t z J V a full fits H' ht _ _ f g y hf hg (dnF f hf v hv ev)
          (upN f hf u hu eu) (dnF g hg v hv gv) (upN g hg u hu gu) l1 l2
      · have gu : g u.1 u.2 ≠ full u.1 u.2 := fun e => eu (ou.trans e)
        have gv : g v.1 v.2 ≠ full v.1 v.2 := fun e => ev (ov.trans e)
        rw [hP2 _ _ eu ev] at l1
        rw [hP2 _ _ gu gv] at l2
        exact gen_upper b t z J V a full fits H' ht _ _ f g y hf hg
          (fun x hx => absurd hx (e0 x)) (up2 f hf eu ev)
          (fun x hx => absurd hx (e0 x)) (up2 g hg gu gv) l1 l2

def fIn (b i1 j1 i2 j2 : Nat) : Nat :=
  (b+1)^2 + (min i1 i2 + 1)*(min j1 j2 + 1) - (i1+1)*(j1+1) - (i2+1)*(j2+1)

def fOut (b i1 j1 i2 j2 : Nat) : Nat :=
  (b+1)^2 + (b+1-max i1 i2)*(b+1-max j1 j2) - (b+1-i1)*(b+1-j1) - (b+1-i2)*(b+1-j2)

def fMix (b i1 j1 i2 j2 : Nat) : Nat :=
  (b+1)^2 - (i1+1)*(j1+1) - (b+1-i2)*(b+1-j2)

theorem Dn_eq (b : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i j : Nat) (hi : i ≤ b) (hj : j ≤ b) :
    Dn J (b+3+i, b+3+j) = (Finset.Icc (b+3) (b+3+i)) ×ˢ (Finset.Icc (b+3) (b+3+j)) := by
  ext w; rw [mem_Dn, hJ w, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; simp only; omega

theorem Up_eq (b : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i j : Nat) (hi : i ≤ b) (hj : j ≤ b) :
    Up J (b+3+i, b+3+j) = (Finset.Icc (b+3+i) (b+3+b)) ×ˢ (Finset.Icc (b+3+j) (b+3+b)) := by
  ext w; rw [mem_Up, hJ w, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; simp only; omega

theorem card_Dn (b : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i j : Nat) (hi : i ≤ b) (hj : j ≤ b) :
    (Dn J (b+3+i, b+3+j)).card = (i+1)*(j+1) := by
  rw [Dn_eq b J hJ i j hi hj, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
  congr 1 <;> omega

theorem card_Up (b : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i j : Nat) (hi : i ≤ b) (hj : j ≤ b) :
    (Up J (b+3+i, b+3+j)).card = (b+1-i)*(b+1-j) := by
  rw [Up_eq b J hJ i j hi hj, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
  congr 1 <;> omega

theorem DnDn_inter (J : Finset (Nat × Nat)) (b i1 j1 i2 j2 : Nat) :
    Dn J (b+3+i1, b+3+j1) ∩ Dn J (b+3+i2, b+3+j2) = Dn J (b+3+min i1 i2, b+3+min j1 j2) := by
  ext w; rw [Finset.mem_inter, mem_Dn, mem_Dn, mem_Dn]; simp only
  constructor
  · rintro ⟨⟨hw, a1, a2⟩, -, a3, a4⟩
    refine ⟨hw, ?_, ?_⟩
    · rcases le_total i1 i2 with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    · rcases le_total j1 j2 with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
  · rintro ⟨hw, a1, a2⟩
    have m1 := min_le_left i1 i2
    have m2 := min_le_right i1 i2
    have m3 := min_le_left j1 j2
    have m4 := min_le_right j1 j2
    exact ⟨⟨hw, by omega, by omega⟩, hw, by omega, by omega⟩

theorem UpUp_inter (J : Finset (Nat × Nat)) (b i1 j1 i2 j2 : Nat) :
    Up J (b+3+i1, b+3+j1) ∩ Up J (b+3+i2, b+3+j2) = Up J (b+3+max i1 i2, b+3+max j1 j2) := by
  ext w; rw [Finset.mem_inter, mem_Up, mem_Up, mem_Up]; simp only
  constructor
  · rintro ⟨⟨hw, a1, a2⟩, -, a3, a4⟩
    refine ⟨hw, ?_, ?_⟩
    · rcases le_total i1 i2 with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    · rcases le_total j1 j2 with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
  · rintro ⟨hw, a1, a2⟩
    have m1 := le_max_left i1 i2
    have m2 := le_max_right i1 i2
    have m3 := le_max_left j1 j2
    have m4 := le_max_right j1 j2
    exact ⟨⟨hw, by omega, by omega⟩, hw, by omega, by omega⟩

theorem card_in (b : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i1 j1 i2 j2 : Nat) (hi1 : i1 ≤ b) (hj1 : j1 ≤ b) (hi2 : i2 ≤ b) (hj2 : j2 ≤ b) :
    ((J \ (Dn J (b+3+i1, b+3+j1) ∪ Dn J (b+3+i2, b+3+j2))) \ ∅).card = fIn b i1 j1 i2 j2 := by
  rw [Finset.sdiff_empty]
  have h1 := Finset.card_sdiff_add_card_eq_card
    (Finset.union_subset (Dn_sub J (b+3+i1, b+3+j1)) (Dn_sub J (b+3+i2, b+3+j2)))
  have h2 := Finset.card_union_add_card_inter (Dn J (b+3+i1, b+3+j1)) (Dn J (b+3+i2, b+3+j2))
  rw [DnDn_inter, card_Dn b J hJ _ _ hi1 hj1, card_Dn b J hJ _ _ hi2 hj2,
    card_Dn b J hJ _ _ (le_trans (min_le_left _ _) hi1) (le_trans (min_le_left _ _) hj1)] at h2
  rw [card_J b J hJ] at h1
  unfold fIn
  omega

theorem card_out (b : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i1 j1 i2 j2 : Nat) (hi1 : i1 ≤ b) (hj1 : j1 ≤ b) (hi2 : i2 ≤ b) (hj2 : j2 ≤ b) :
    ((J \ ∅) \ (Up J (b+3+i1, b+3+j1) ∪ Up J (b+3+i2, b+3+j2))).card = fOut b i1 j1 i2 j2 := by
  rw [Finset.sdiff_empty]
  have h1 := Finset.card_sdiff_add_card_eq_card
    (Finset.union_subset (Up_sub J (b+3+i1, b+3+j1)) (Up_sub J (b+3+i2, b+3+j2)))
  have h2 := Finset.card_union_add_card_inter (Up J (b+3+i1, b+3+j1)) (Up J (b+3+i2, b+3+j2))
  rw [UpUp_inter, card_Up b J hJ _ _ hi1 hj1, card_Up b J hJ _ _ hi2 hj2,
    card_Up b J hJ _ _ (max_le hi1 hi2) (max_le hj1 hj2)] at h2
  rw [card_J b J hJ] at h1
  unfold fOut
  omega

theorem card_mix (b : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i1 j1 i2 j2 : Nat) (hi1 : i1 ≤ b) (hj1 : j1 ≤ b) (hi2 : i2 ≤ b) (hj2 : j2 ≤ b)
    (hvu : ¬ (i2 ≤ i1 ∧ j2 ≤ j1)) :
    ((J \ Dn J (b+3+i1, b+3+j1)) \ Up J (b+3+i2, b+3+j2)).card = fMix b i1 j1 i2 j2 := by
  have hsub : Up J (b+3+i2, b+3+j2) ⊆ J \ Dn J (b+3+i1, b+3+j1) := by
    intro w hw
    refine Finset.mem_sdiff.2 ⟨Up_sub J _ hw, fun h => ?_⟩
    have a1 := (mem_Dn J _ w).1 h
    have a2 := (mem_Up J _ w).1 hw
    simp only at a1 a2
    exact hvu ⟨by omega, by omega⟩
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  have h2 := Finset.card_sdiff_add_card_eq_card (Dn_sub J (b+3+i1, b+3+j1))
  rw [card_Up b J hJ _ _ hi2 hj2] at h1
  rw [card_Dn b J hJ _ _ hi1 hj1, card_J b J hJ] at h2
  unfold fMix
  omega

theorem cst_in (b r : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i1 j1 i2 j2 : Nat) (hi1 : i1 ≤ b) (hj1 : j1 ≤ b) (hi2 : i2 ≤ b) (hj2 : j2 ≤ b) :
    cst b r ((J \ (Dn J (b+3+i1, b+3+j1) ∪ Dn J (b+3+i2, b+3+j2))) \ ∅) =
      r * fIn b i1 j1 i2 j2 + (if (i1 = b ∧ j1 = b) ∨ (i2 = b ∧ j2 = b) then 0 else 1) := by
  have hbot : (b+3, b+3) ∈ J := (hJ _).2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have htop : (b+3+b, b+3+b) ∈ J := (hJ _).2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  have nb : (b+3, b+3) ∉ (J \ (Dn J (b+3+i1, b+3+j1) ∪ Dn J (b+3+i2, b+3+j2))) \ ∅ := by
    rw [mem_FR]; intro h
    exact h.2.1 (Finset.mem_union.2 (Or.inl ((mem_Dn J _ _).2 ⟨hbot, by simp only; omega,
      by simp only; omega⟩)))
  unfold cst
  rw [card_in b J hJ i1 j1 i2 j2 hi1 hj1 hi2 hj2, if_neg nb]
  by_cases c : (i1 = b ∧ j1 = b) ∨ (i2 = b ∧ j2 = b)
  · have nt : (b+3+b, b+3+b) ∉ (J \ (Dn J (b+3+i1, b+3+j1) ∪ Dn J (b+3+i2, b+3+j2))) \ ∅ := by
      rw [mem_FR]; intro h
      apply h.2.1
      rcases c with c | c
      · exact Finset.mem_union.2 (Or.inl ((mem_Dn J _ _).2 ⟨htop, by simp only; omega,
          by simp only; omega⟩))
      · exact Finset.mem_union.2 (Or.inr ((mem_Dn J _ _).2 ⟨htop, by simp only; omega,
          by simp only; omega⟩))
    rw [if_neg nt, if_pos c]
  · have yt : (b+3+b, b+3+b) ∈ (J \ (Dn J (b+3+i1, b+3+j1) ∪ Dn J (b+3+i2, b+3+j2))) \ ∅ := by
      rw [mem_FR]
      refine ⟨htop, fun h => ?_, Finset.notMem_empty _⟩
      rcases Finset.mem_union.1 h with h | h
      · have := (mem_Dn J _ _).1 h; simp only at this; exact c (Or.inl ⟨by omega, by omega⟩)
      · have := (mem_Dn J _ _).1 h; simp only at this; exact c (Or.inr ⟨by omega, by omega⟩)
    rw [if_pos yt, if_neg c]

theorem cst_out (b r : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i1 j1 i2 j2 : Nat) (hi1 : i1 ≤ b) (hj1 : j1 ≤ b) (hi2 : i2 ≤ b) (hj2 : j2 ≤ b) :
    cst b r ((J \ ∅) \ (Up J (b+3+i1, b+3+j1) ∪ Up J (b+3+i2, b+3+j2))) =
      r * fOut b i1 j1 i2 j2 + (if (i1 = 0 ∧ j1 = 0) ∨ (i2 = 0 ∧ j2 = 0) then 0 else 1) := by
  have hbot : (b+3, b+3) ∈ J := (hJ _).2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have htop : (b+3+b, b+3+b) ∈ J := (hJ _).2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  have nt : (b+3+b, b+3+b) ∉ (J \ ∅) \ (Up J (b+3+i1, b+3+j1) ∪ Up J (b+3+i2, b+3+j2)) := by
    rw [mem_FR]; intro h
    exact h.2.2 (Finset.mem_union.2 (Or.inl ((mem_Up J _ _).2 ⟨htop, by simp only; omega,
      by simp only; omega⟩)))
  unfold cst
  rw [card_out b J hJ i1 j1 i2 j2 hi1 hj1 hi2 hj2, if_neg nt]
  by_cases c : (i1 = 0 ∧ j1 = 0) ∨ (i2 = 0 ∧ j2 = 0)
  · have nb : (b+3, b+3) ∉ (J \ ∅) \ (Up J (b+3+i1, b+3+j1) ∪ Up J (b+3+i2, b+3+j2)) := by
      rw [mem_FR]; intro h
      apply h.2.2
      rcases c with c | c
      · exact Finset.mem_union.2 (Or.inl ((mem_Up J _ _).2 ⟨hbot, by simp only; omega,
          by simp only; omega⟩))
      · exact Finset.mem_union.2 (Or.inr ((mem_Up J _ _).2 ⟨hbot, by simp only; omega,
          by simp only; omega⟩))
    rw [if_neg nb, if_pos c]
  · have yb : (b+3, b+3) ∈ (J \ ∅) \ (Up J (b+3+i1, b+3+j1) ∪ Up J (b+3+i2, b+3+j2)) := by
      rw [mem_FR]
      refine ⟨hbot, Finset.notMem_empty _, fun h => ?_⟩
      rcases Finset.mem_union.1 h with h | h
      · have := (mem_Up J _ _).1 h; simp only at this; exact c (Or.inl ⟨by omega, by omega⟩)
      · have := (mem_Up J _ _).1 h; simp only at this; exact c (Or.inr ⟨by omega, by omega⟩)
    rw [if_pos yb, if_neg c]

theorem cst_mix (b r : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i1 j1 i2 j2 : Nat) (hi1 : i1 ≤ b) (hj1 : j1 ≤ b) (hi2 : i2 ≤ b) (hj2 : j2 ≤ b)
    (hvu : ¬ (i2 ≤ i1 ∧ j2 ≤ j1)) :
    cst b r ((J \ Dn J (b+3+i1, b+3+j1)) \ Up J (b+3+i2, b+3+j2)) = r * fMix b i1 j1 i2 j2 := by
  have hbot : (b+3, b+3) ∈ J := (hJ _).2 ⟨le_rfl, by omega, le_rfl, by omega⟩
  have htop : (b+3+b, b+3+b) ∈ J := (hJ _).2 ⟨by omega, le_rfl, by omega, le_rfl⟩
  have nb : (b+3, b+3) ∉ (J \ Dn J (b+3+i1, b+3+j1)) \ Up J (b+3+i2, b+3+j2) := by
    rw [mem_FR]; intro h
    exact h.2.1 ((mem_Dn J _ _).2 ⟨hbot, by simp only; omega, by simp only; omega⟩)
  have nt : (b+3+b, b+3+b) ∉ (J \ Dn J (b+3+i1, b+3+j1)) \ Up J (b+3+i2, b+3+j2) := by
    rw [mem_FR]; intro h
    exact h.2.2 ((mem_Up J _ _).2 ⟨htop, by simp only; omega, by simp only; omega⟩)
  unfold cst
  rw [card_mix b J hJ i1 j1 i2 j2 hi1 hj1 hi2 hj2 hvu, if_neg nb, if_neg nt]
  omega

theorem works2_area (b t z q : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (i1 j1 i2 j2 : Nat) (hi1 : i1 ≤ b) (hj1 : j1 ≤ b) (hi2 : i2 ≤ b) (hj2 : j2 ≤ b) :
    Works2 b t z J V a full fits (b+3+i1, b+3+j1) (b+3+i2, b+3+j2) q ↔
      (2 + (2*t+z-3) * fIn b i1 j1 i2 j2 +
          (if (i1 = b ∧ j1 = b) ∨ (i2 = b ∧ j2 = b) then 0 else 1) ≤ q ∧
       2 + (2*t+z-3) * fOut b i1 j1 i2 j2 +
          (if (i1 = 0 ∧ j1 = 0) ∨ (i2 = 0 ∧ j2 = 0) then 0 else 1) ≤ q ∧
       (¬ (i2 ≤ i1 ∧ j2 ≤ j1) → 2 + (2*t+z-3) * fMix b i1 j1 i2 j2 ≤ q) ∧
       (¬ (i1 ≤ i2 ∧ j1 ≤ j2) → 2 + (2*t+z-3) * fMix b i2 j2 i1 j1 ≤ q)) := by
  have hJ := H.2.1
  have hu : (b+3+i1, b+3+j1) ∈ J := (hJ _).2 ⟨by simp only; omega, by simp only; omega,
    by simp only; omega, by simp only; omega⟩
  have hv : (b+3+i2, b+3+j2) ∈ J := (hJ _).2 ⟨by simp only; omega, by simp only; omega,
    by simp only; omega, by simp only; omega⟩
  rw [works2_iff b t z q J V a full fits H ht _ _ hu hv,
    cst_in b _ J hJ i1 j1 i2 j2 hi1 hj1 hi2 hj2, cst_out b _ J hJ i1 j1 i2 j2 hi1 hj1 hi2 hj2,
    ← add_assoc, ← add_assoc]
  have e1 : ((b+3+i2, b+3+j2).1 ≤ (b+3+i1, b+3+j1).1 ∧ (b+3+i2, b+3+j2).2 ≤ (b+3+i1, b+3+j1).2) ↔
      (i2 ≤ i1 ∧ j2 ≤ j1) := by simp only; omega
  have e2 : ((b+3+i1, b+3+j1).1 ≤ (b+3+i2, b+3+j2).1 ∧ (b+3+i1, b+3+j1).2 ≤ (b+3+i2, b+3+j2).2) ↔
      (i1 ≤ i2 ∧ j1 ≤ j2) := by simp only; omega
  rw [e1, e2]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · constructor
    · intro h hx
      have := h hx
      rwa [cst_mix b _ J hJ i1 j1 i2 j2 hi1 hj1 hi2 hj2 hx] at this
    · intro h hx
      rw [cst_mix b _ J hJ i1 j1 i2 j2 hi1 hj1 hi2 hj2 hx]
      exact h hx
  · constructor
    · intro h hx
      have := h hx
      rwa [cst_mix b _ J hJ i2 j2 i1 j1 hi2 hj2 hi1 hj1 hx] at this
    · intro h hx
      rw [cst_mix b _ J hJ i2 j2 i1 j1 hi2 hj2 hi1 hj1 hx]
      exact h hx

def dII (n i1 i2 j1 j2 : Nat) : Nat := (i1+1)*(i2+1) + (j1+1)*(j2+1) - (min i1 j1 + 1)*(min i2 j2 + 1)
def dOO (n i1 i2 j1 j2 : Nat) : Nat := (n-i1)*(n-i2) + (n-j1)*(n-j2) - (n - max i1 j1)*(n - max i2 j2)
def dIO (n i1 i2 j1 j2 : Nat) : Nat := (i1+1)*(i2+1) + (n-j1)*(n-j2)
def dOI (n i1 i2 j1 j2 : Nat) : Nat := (n-i1)*(n-i2) + (j1+1)*(j2+1)

theorem in_sum (b : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i1 j1 i2 j2 : Nat) (hi1 : i1 ≤ b) (hj1 : j1 ≤ b) (hi2 : i2 ≤ b) (hj2 : j2 ≤ b) :
    fIn b i1 j1 i2 j2 + ((i1+1)*(j1+1) + (i2+1)*(j2+1) - (min i1 i2 + 1)*(min j1 j2 + 1)) =
      (b+1)^2 := by
  have e := card_in b J hJ i1 j1 i2 j2 hi1 hj1 hi2 hj2
  rw [Finset.sdiff_empty] at e
  have h1 := Finset.card_sdiff_add_card_eq_card
    (Finset.union_subset (Dn_sub J (b+3+i1, b+3+j1)) (Dn_sub J (b+3+i2, b+3+j2)))
  have h2 := Finset.card_union_add_card_inter (Dn J (b+3+i1, b+3+j1)) (Dn J (b+3+i2, b+3+j2))
  rw [DnDn_inter, card_Dn b J hJ _ _ hi1 hj1, card_Dn b J hJ _ _ hi2 hj2,
    card_Dn b J hJ _ _ (le_trans (min_le_left _ _) hi1) (le_trans (min_le_left _ _) hj1)] at h2
  rw [card_J b J hJ, e] at h1
  omega

theorem out_sum (b : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i1 j1 i2 j2 : Nat) (hi1 : i1 ≤ b) (hj1 : j1 ≤ b) (hi2 : i2 ≤ b) (hj2 : j2 ≤ b) :
    fOut b i1 j1 i2 j2 + ((b+1-i1)*(b+1-j1) + (b+1-i2)*(b+1-j2) -
      (b+1-max i1 i2)*(b+1-max j1 j2)) = (b+1)^2 := by
  have e := card_out b J hJ i1 j1 i2 j2 hi1 hj1 hi2 hj2
  rw [Finset.sdiff_empty] at e
  have h1 := Finset.card_sdiff_add_card_eq_card
    (Finset.union_subset (Up_sub J (b+3+i1, b+3+j1)) (Up_sub J (b+3+i2, b+3+j2)))
  have h2 := Finset.card_union_add_card_inter (Up J (b+3+i1, b+3+j1)) (Up J (b+3+i2, b+3+j2))
  rw [UpUp_inter, card_Up b J hJ _ _ hi1 hj1, card_Up b J hJ _ _ hi2 hj2,
    card_Up b J hJ _ _ (max_le hi1 hi2) (max_le hj1 hj2)] at h2
  rw [card_J b J hJ, e] at h1
  omega

theorem mix_sum (b : Nat) (J : Finset (Nat × Nat))
    (hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b))
    (i1 j1 i2 j2 : Nat) (hi1 : i1 ≤ b) (hj1 : j1 ≤ b) (hi2 : i2 ≤ b) (hj2 : j2 ≤ b)
    (hvu : ¬ (i2 ≤ i1 ∧ j2 ≤ j1)) :
    fMix b i1 j1 i2 j2 + ((i1+1)*(j1+1) + (b+1-i2)*(b+1-j2)) = (b+1)^2 := by
  have e := card_mix b J hJ i1 j1 i2 j2 hi1 hj1 hi2 hj2 hvu
  have hsub : Up J (b+3+i2, b+3+j2) ⊆ J \ Dn J (b+3+i1, b+3+j1) := by
    intro w hw
    refine Finset.mem_sdiff.2 ⟨Up_sub J _ hw, fun h => ?_⟩
    have a1 := (mem_Dn J _ w).1 h
    have a2 := (mem_Up J _ w).1 hw
    simp only at a1 a2
    exact hvu ⟨by omega, by omega⟩
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  have h2 := Finset.card_sdiff_add_card_eq_card (Dn_sub J (b+3+i1, b+3+j1))
  rw [card_Up b J hJ _ _ hi2 hj2, e] at h1
  rw [card_Dn b J hJ _ _ hi1 hj1, card_J b J hJ] at h2
  omega

theorem lo_step (r F D S q : Nat) (hs : F + D = S) (hc : 2 + r*F ≤ q) : 2 + r*S ≤ q + r*D := by
  subst hs; rw [Nat.mul_add]; omega

theorem up_step (r F D S q e : Nat) (hs : F + D = S) (he : e ≤ 1) (hc : 3 + r*S ≤ q + r*D) :
    2 + r*F + e ≤ q := by
  subst hs; rw [Nat.mul_add] at hc; omega

theorem up_step0 (r F D S q : Nat) (hs : F + D = S) (hc : 3 + r*S ≤ q + r*D) :
    2 + r*F ≤ q := by
  subst hs; rw [Nat.mul_add] at hc; omega

theorem ite01 (p : Prop) [Decidable p] : (if p then 0 else 1) ≤ 1 := by
  split <;> omega

theorem works2_lower (b t z q : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (i1 i2 j1 j2 : Nat) (hi1 : i1 ≤ b) (hi2 : i2 ≤ b) (hj1 : j1 ≤ b) (hj2 : j2 ≤ b)
    (hw : Works2 b t z J V a full fits (b+3+i1, b+3+i2) (b+3+j1, b+3+j2) q) :
    2 + (2*t+z-3)*(b+1)^2 ≤ q + (2*t+z-3)*dII (b+1) i1 i2 j1 j2 ∧
    2 + (2*t+z-3)*(b+1)^2 ≤ q + (2*t+z-3)*dOO (b+1) i1 i2 j1 j2 ∧
    (¬ (j1 ≤ i1 ∧ j2 ≤ i2) → 2 + (2*t+z-3)*(b+1)^2 ≤ q + (2*t+z-3)*dIO (b+1) i1 i2 j1 j2) ∧
    (¬ (i1 ≤ j1 ∧ i2 ≤ j2) → 2 + (2*t+z-3)*(b+1)^2 ≤ q + (2*t+z-3)*dOI (b+1) i1 i2 j1 j2) := by
  have hJ := H.2.1
  obtain ⟨c1, c2, c3, c4⟩ :=
    (works2_area b t z q J V a full fits H ht i1 i2 j1 j2 hi1 hi2 hj1 hj2).1 hw
  have s1 : fIn b i1 i2 j1 j2 + dII (b+1) i1 i2 j1 j2 = (b+1)^2 := by
    have := in_sum b J hJ i1 i2 j1 j2 hi1 hi2 hj1 hj2
    unfold dII; omega
  have s2 : fOut b i1 i2 j1 j2 + dOO (b+1) i1 i2 j1 j2 = (b+1)^2 := by
    have := out_sum b J hJ i1 i2 j1 j2 hi1 hi2 hj1 hj2
    unfold dOO; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lo_step _ _ _ _ _ s1 (le_trans (Nat.le_add_right _ _) c1)
  · exact lo_step _ _ _ _ _ s2 (le_trans (Nat.le_add_right _ _) c2)
  · intro hx
    have s3 : fMix b i1 i2 j1 j2 + dIO (b+1) i1 i2 j1 j2 = (b+1)^2 := by
      have := mix_sum b J hJ i1 i2 j1 j2 hi1 hi2 hj1 hj2 hx
      unfold dIO; omega
    exact lo_step _ _ _ _ _ s3 (c3 hx)
  · intro hx
    have s4 : fMix b j1 j2 i1 i2 + dOI (b+1) i1 i2 j1 j2 = (b+1)^2 := by
      have := mix_sum b J hJ j1 j2 i1 i2 hj1 hj2 hi1 hi2 hx
      unfold dOI; omega
    exact lo_step _ _ _ _ _ s4 (c4 hx)

theorem works2_upper (b t z q : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (i1 i2 j1 j2 : Nat) (hi1 : i1 ≤ b) (hi2 : i2 ≤ b) (hj1 : j1 ≤ b) (hj2 : j2 ≤ b)
    (hII : 3 + (2*t+z-3)*(b+1)^2 ≤ q + (2*t+z-3)*dII (b+1) i1 i2 j1 j2)
    (hOO : 3 + (2*t+z-3)*(b+1)^2 ≤ q + (2*t+z-3)*dOO (b+1) i1 i2 j1 j2)
    (hIO : ¬ (j1 ≤ i1 ∧ j2 ≤ i2) → 3 + (2*t+z-3)*(b+1)^2 ≤ q + (2*t+z-3)*dIO (b+1) i1 i2 j1 j2)
    (hOI : ¬ (i1 ≤ j1 ∧ i2 ≤ j2) → 3 + (2*t+z-3)*(b+1)^2 ≤ q + (2*t+z-3)*dOI (b+1) i1 i2 j1 j2) :
    Works2 b t z J V a full fits (b+3+i1, b+3+i2) (b+3+j1, b+3+j2) q := by
  have hJ := H.2.1
  have s1 : fIn b i1 i2 j1 j2 + dII (b+1) i1 i2 j1 j2 = (b+1)^2 := by
    have := in_sum b J hJ i1 i2 j1 j2 hi1 hi2 hj1 hj2
    unfold dII; omega
  have s2 : fOut b i1 i2 j1 j2 + dOO (b+1) i1 i2 j1 j2 = (b+1)^2 := by
    have := out_sum b J hJ i1 i2 j1 j2 hi1 hi2 hj1 hj2
    unfold dOO; omega
  refine (works2_area b t z q J V a full fits H ht i1 i2 j1 j2 hi1 hi2 hj1 hj2).2
    ⟨up_step _ _ _ _ _ _ s1 (ite01 _) hII, up_step _ _ _ _ _ _ s2 (ite01 _) hOO, ?_, ?_⟩
  · intro hx
    have s3 : fMix b i1 i2 j1 j2 + dIO (b+1) i1 i2 j1 j2 = (b+1)^2 := by
      have := mix_sum b J hJ i1 i2 j1 j2 hi1 hi2 hj1 hj2 hx
      unfold dIO; omega
    exact up_step0 _ _ _ _ _ s3 (hIO hx)
  · intro hx
    have s4 : fMix b j1 j2 i1 i2 + dOI (b+1) i1 i2 j1 j2 = (b+1)^2 := by
      have := mix_sum b J hJ j1 j2 i1 i2 hj1 hj2 hi1 hi2 hx
      unfold dOI; omega
    exact up_step0 _ _ _ _ _ s4 (hOI hx)

theorem ro_sqrt : (Real.sqrt 2)^2 = 2 ∧ 0 ≤ Real.sqrt 2 ∧ 4/3 ≤ Real.sqrt 2 ∧
    Real.sqrt 2 ≤ 17/12 := by
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  refine ⟨h2, h0, ?_, ?_⟩ <;> nlinarith

theorem ro_aux (u v d e : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ u) (he0 : 0 ≤ e) (he : e ≤ v)
    (hu : u ≤ 1/2) (hv : v ≤ 1/2) :
    2*v*(d*e) ≤ (1-v)*(d*(1-v)+e*(1-u)) := by
  have hv0 : 0 ≤ v := le_trans he0 he
  have hu0 : 0 ≤ u := le_trans hd0 hd
  have h1 : d*e ≤ d*v := mul_le_mul_of_nonneg_left he hd0
  have h2 : d*e ≤ e*u := by
    have := mul_le_mul_of_nonneg_left hd he0
    linarith [mul_comm d e]
  have h3 : 2*v*(d*e) ≤ v*(d*v+e*u) := by
    have := mul_le_mul_of_nonneg_left (by linarith : 2*(d*e) ≤ d*v+e*u) hv0
    linarith
  have h4 : d*(v*v) ≤ d*((1-v)*(1-v)) := by
    apply mul_le_mul_of_nonneg_left _ hd0; nlinarith
  have h5 : e*(u*v) ≤ e*((1-v)*(1-u)) := by
    apply mul_le_mul_of_nonneg_left _ he0; nlinarith
  nlinarith

theorem ro_core (s u v d e : ℝ) (hs : s^2 = 2)
    (hd1 : -u ≤ d) (hd2 : d ≤ u) (he1 : -v ≤ e) (he2 : e ≤ v)
    (hu : u ≤ 1/2) (hv : v ≤ 1/2) (hv3 : 1/3 ≤ v) :
    u+v-3*u*v + d*e + d*(1-v) + e*(1-u) ≤ 6-4*s ∨
    u+v-3*u*v + d*e - d*(1-v) - e*(1-u) ≤ 6-4*s ∨
    2*u*(1-v) + 2*(d*e) ≤ 6-4*s := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hII, hOO, hIO⟩ := hcon
  have hK : 0 ≤ (v-(s-1))^2 := sq_nonneg _
  have hv1 : 0 < 2*(1-v) := by linarith
  have hv2 : 0 ≤ 3*v - 1 := by linarith
  have EII : 0 < 2*(1-v)*((u+v-3*u*v + d*e + d*(1-v) + e*(1-u)) - (6-4*s)) +
      (3*v-1)*((2*u*(1-v) + 2*(d*e)) - (6-4*s)) := by
    have h1 := mul_pos hv1 (sub_pos.mpr hII)
    have h2 := mul_nonneg hv2 (sub_pos.mpr hIO).le
    linarith
  have EOO : 0 < 2*(1-v)*((u+v-3*u*v + d*e - d*(1-v) - e*(1-u)) - (6-4*s)) +
      (3*v-1)*((2*u*(1-v) + 2*(d*e)) - (6-4*s)) := by
    have h1 := mul_pos hv1 (sub_pos.mpr hOO)
    have h2 := mul_nonneg hv2 (sub_pos.mpr hIO).le
    linarith
  have idII : 2*(1-v)*((u+v-3*u*v + d*e + d*(1-v) + e*(1-u)) - (6-4*s)) +
      (3*v-1)*((2*u*(1-v) + 2*(d*e)) - (6-4*s)) =
      -2*(v-(s-1))^2 + 4*v*(d*e) + 2*(1-v)*(d*(1-v)+e*(1-u)) := by
    linear_combination 2*hs
  have idOO : 2*(1-v)*((u+v-3*u*v + d*e - d*(1-v) - e*(1-u)) - (6-4*s)) +
      (3*v-1)*((2*u*(1-v) + 2*(d*e)) - (6-4*s)) =
      -2*(v-(s-1))^2 + 4*v*(d*e) - 2*(1-v)*(d*(1-v)+e*(1-u)) := by
    linear_combination 2*hs
  rw [idII] at EII
  rw [idOO] at EOO
  have hv0 : 0 ≤ v := by linarith
  rcases le_total 0 d with hd | hd <;> rcases le_total 0 e with he | he
  · have := ro_aux u v d e hd hd2 he he2 hu hv
    linarith
  · have hde : d*e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd he
    have := mul_nonneg hv0 (neg_nonneg.mpr hde)
    linarith
  · have hde : d*e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd he
    have := mul_nonneg hv0 (neg_nonneg.mpr hde)
    linarith
  · have := ro_aux u v (-d) (-e) (by linarith) (by linarith) (by linarith) (by linarith) hu hv
    have e1 : (-d)*(-e) = d*e := by ring
    rw [e1] at this
    linarith

theorem ro_low (s u v d e : ℝ) (hs : s^2 = 2) (hs0 : 0 ≤ s)
    (hd1 : -u ≤ d) (hd2 : d ≤ u) (he1 : -v ≤ e) (he2 : e ≤ v)
    (hu3 : u < 1/3) (hv3 : v < 1/3) :
    u+v-3*u*v + d*e + d*(1-v) + e*(1-u) ≤ 6-4*s ∨
    u+v-3*u*v + d*e - d*(1-v) - e*(1-u) ≤ 6-4*s := by
  have hg : 1/3 ≤ 6-4*s := by nlinarith
  have hS : u+v-3*u*v ≤ 1/3 := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 1-3*u) (by linarith : (0:ℝ) ≤ 1-3*v)
    nlinarith
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  rcases le_total 0 d with hd | hd <;> rcases le_total 0 e with he | he
  · right
    have h1 : d*e ≤ d*(1-v) := mul_le_mul_of_nonneg_left (by linarith) hd
    have h2 : 0 ≤ e*(1-u) := mul_nonneg he (by linarith)
    linarith
  · have hde : d*e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd he
    rcases le_total (d*(1-v) + e*(1-u)) 0 with h | h
    · left; linarith
    · right; linarith
  · have hde : d*e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd he
    rcases le_total (d*(1-v) + e*(1-u)) 0 with h | h
    · left; linarith
    · right; linarith
  · left
    have h1 : (-d)*(-e) ≤ (-d)*(1-v) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : e*(1-u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg he (by linarith)
    nlinarith

theorem ro_prod (x y c : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : c^2 ≤ x*y) : (1-x)*(1-y) ≤ (1-c)^2 := by
  rcases le_total c x with hx | hx
  · rcases le_total c y with hy | hy
    · have h1 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy1)
      have h2 := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hc1)
      nlinarith
    · have h1 := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy1)
      have h2 : y*((1-x)*(1-y) - (1-c)^2) + (y-c)^2 ≤ 0 := by nlinarith
      by_contra hn
      push_neg at hn
      have h3 : 0 < (1-x)*(1-y) - (1-c)^2 := by linarith
      rcases eq_or_lt_of_le hy0 with h0 | h0
      · subst h0
        have hc : c^2 = 0 := by nlinarith [sq_nonneg c]
        have hc' : c = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hc
        subst hc'
        nlinarith
      · nlinarith [mul_pos h0 h3, sq_nonneg (y-c)]
  · have h1 := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx1)
    have h2 : x*((1-x)*(1-y) - (1-c)^2) + (x-c)^2 ≤ 0 := by nlinarith
    by_contra hn
    push_neg at hn
    have h3 : 0 < (1-x)*(1-y) - (1-c)^2 := by linarith
    rcases eq_or_lt_of_le hx0 with h0 | h0
    · subst h0
      have hc : c^2 = 0 := by nlinarith [sq_nonneg c]
      have hc' : c = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hc
      subst hc'
      nlinarith
    · nlinarith [mul_pos h0 h3, sq_nonneg (x-c)]

theorem ro_comp (s x1 y1 x2 y2 : ℝ) (hs : s^2 = 2) (hs1 : 4/3 ≤ s) (hs2 : s ≤ 17/12)
    (h1 : 0 ≤ x1) (h2 : x1 ≤ 1) (h3 : 0 ≤ y1) (h4 : y1 ≤ 1)
    (h5 : 0 ≤ x2) (h6 : x2 ≤ 1) (h7 : 0 ≤ y2) (h8 : y2 ≤ 1) :
    x2*y2 ≤ 6-4*s ∨ (1-x1)*(1-y1) ≤ 6-4*s ∨ x1*y1 + (1-x2)*(1-y2) ≤ 6-4*s := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hA, hB, hC⟩ := hcon
  have hc0 : 0 ≤ s - 1 := by linarith
  have hc1 : s - 1 ≤ 1 := by linarith
  have hg : (1-(s-1))^2 = 6-4*s := by linear_combination hs
  have hg2 : 2*(s-1)^2 = 6-4*s := by linear_combination 2*hs
  have k1 : x1*y1 < (s-1)^2 := by
    by_contra hk
    push_neg at hk
    have := ro_prod x1 y1 (s-1) h1 h2 h3 h4 hc0 hc1 hk
    linarith
  have k2 : (1-x2)*(1-y2) < (s-1)^2 := by
    by_contra hk
    push_neg at hk
    have := ro_prod (1-x2) (1-y2) (s-1) (by linarith) (by linarith) (by linarith)
      (by linarith) hc0 hc1 hk
    have e : (1-(1-x2))*(1-(1-y2)) = x2*y2 := by ring
    rw [e] at this
    linarith
  linarith

theorem ro_cross (s x1 y1 x2 y2 : ℝ) (hs : s^2 = 2) (hs1 : 4/3 ≤ s) (hs2 : s ≤ 17/12)
    (h1 : 0 ≤ x1) (h2 : x1 ≤ x2) (h3 : x2 ≤ 1) (h4 : 0 ≤ y2) (h5 : y2 ≤ y1) (h6 : y1 ≤ 1) :
    x1*y1 + x2*y2 - x1*y2 ≤ 6-4*s ∨
    (1-x1)*(1-y1) + (1-x2)*(1-y2) - (1-x2)*(1-y1) ≤ 6-4*s ∨
    x1*y1 + (1-x2)*(1-y2) ≤ 6-4*s ∨
    (1-x1)*(1-y1) + x2*y2 ≤ 6-4*s := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (x1+1-x2)/2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (y2+1-y1)/2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (x1+x2-1)/2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (y2+y1-1)/2 := ⟨_, rfl⟩
  have eII : x1*y1 + x2*y2 - x1*y2 = u+v-3*u*v + d*e + d*(1-v) + e*(1-u) := by
    subst hu hv hd he; ring
  have eOO : (1-x1)*(1-y1) + (1-x2)*(1-y2) - (1-x2)*(1-y1) =
      u+v-3*u*v + d*e - d*(1-v) - e*(1-u) := by
    subst hu hv hd he; ring
  have eIO : x1*y1 + (1-x2)*(1-y2) = 2*u*(1-v) + 2*(d*e) := by
    subst hu hv hd he; ring
  have eOI : (1-x1)*(1-y1) + x2*y2 = 2*v*(1-u) + 2*(e*d) := by
    subst hu hv hd he; ring
  rw [eII, eOO, eIO, eOI]
  have hd1 : -u ≤ d := by rw [hu, hd]; linarith
  have hd2 : d ≤ u := by rw [hu, hd]; linarith
  have he1 : -v ≤ e := by rw [hv, he]; linarith
  have he2 : e ≤ v := by rw [hv, he]; linarith
  have hu2 : u ≤ 1/2 := by rw [hu]; linarith
  have hv2 : v ≤ 1/2 := by rw [hv]; linarith
  rcases le_or_gt (1/3) v with hv3 | hv3
  · rcases ro_core s u v d e hs hd1 hd2 he1 he2 hu2 hv2 hv3 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases le_or_gt (1/3) u with hu3 | hu3
    · rcases ro_core s v u e d hs he1 he2 hd1 hd2 hv2 hu2 hu3 with h | h | h
      · left; linarith
      · right; left; linarith
      · right; right; right; linarith
    · rcases ro_low s u v d e hs (by linarith) hd1 hd2 he1 he2 hu3 hv3 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

theorem ro_scale (N E x G : ℝ) (hE : E = N^2 * x) (h : x ≤ G) : E ≤ G * N^2 := by
  have := mul_le_mul_of_nonneg_left h (sq_nonneg N)
  rw [hE]
  linarith

theorem ro_comp_h (N X1 Y1 X2 Y2 : ℝ) (hN : 0 < N) (h1 : 0 ≤ X1) (h2 : X1 ≤ N)
    (h3 : 0 ≤ Y1) (h4 : Y1 ≤ N) (h5 : 0 ≤ X2) (h6 : X2 ≤ N) (h7 : 0 ≤ Y2) (h8 : Y2 ≤ N) :
    X2*Y2 ≤ (6-4*Real.sqrt 2)*N^2 ∨ (N-X1)*(N-Y1) ≤ (6-4*Real.sqrt 2)*N^2 ∨
    X1*Y1 + (N-X2)*(N-Y2) ≤ (6-4*Real.sqrt 2)*N^2 := by
  obtain ⟨hs, _, hs1, hs2⟩ := ro_sqrt
  have hN' : N ≠ 0 := hN.ne'
  have k := ro_comp (Real.sqrt 2) (X1/N) (Y1/N) (X2/N) (Y2/N) hs hs1 hs2
    (div_nonneg h1 hN.le) ((div_le_one hN).mpr h2) (div_nonneg h3 hN.le) ((div_le_one hN).mpr h4)
    (div_nonneg h5 hN.le) ((div_le_one hN).mpr h6) (div_nonneg h7 hN.le) ((div_le_one hN).mpr h8)
  rcases k with k | k | k
  · left
    exact ro_scale N _ _ _ (by field_simp) k
  · right; left
    exact ro_scale N _ _ _ (by field_simp) k
  · right; right
    exact ro_scale N _ _ _ (by field_simp) k

theorem ro_cross_h (N X1 Y1 X2 Y2 : ℝ) (hN : 0 < N) (h1 : 0 ≤ X1) (h2 : X1 ≤ X2)
    (h3 : X2 ≤ N) (h4 : 0 ≤ Y2) (h5 : Y2 ≤ Y1) (h6 : Y1 ≤ N) :
    X1*Y1 + X2*Y2 - X1*Y2 ≤ (6-4*Real.sqrt 2)*N^2 ∨
    (N-X1)*(N-Y1) + (N-X2)*(N-Y2) - (N-X2)*(N-Y1) ≤ (6-4*Real.sqrt 2)*N^2 ∨
    X1*Y1 + (N-X2)*(N-Y2) ≤ (6-4*Real.sqrt 2)*N^2 ∨
    (N-X1)*(N-Y1) + X2*Y2 ≤ (6-4*Real.sqrt 2)*N^2 := by
  obtain ⟨hs, _, hs1, hs2⟩ := ro_sqrt
  have hN' : N ≠ 0 := hN.ne'
  have k := ro_cross (Real.sqrt 2) (X1/N) (Y1/N) (X2/N) (Y2/N) hs hs1 hs2
    (div_nonneg h1 hN.le) (div_le_div_of_nonneg_right h2 hN.le) ((div_le_one hN).mpr h3)
    (div_nonneg h4 hN.le) (div_le_div_of_nonneg_right h5 hN.le) ((div_le_one hN).mpr h6)
  rcases k with k | k | k | k
  · left
    exact ro_scale N _ _ _ (by field_simp) k
  · right; left
    exact ro_scale N _ _ _ (by field_simp) k
  · right; right; left
    exact ro_scale N _ _ _ (by field_simp) k
  · right; right; right
    exact ro_scale N _ _ _ (by field_simp) k

theorem real_lower (N x1 x2 y1 y2 : ℝ) (hx1 : 0 < x1) (hx1' : x1 < N) (hx2 : 0 < x2) (hx2' : x2 < N)
    (hy1 : 0 < y1) (hy1' : y1 < N) (hy2 : 0 < y2) (hy2' : y2 < N) (hne : x1 ≠ y1 ∨ x2 ≠ y2) :
    x1*x2 + y1*y2 - min x1 y1 * min x2 y2 ≤ (6-4*Real.sqrt 2)*N^2 ∨
    (N-x1)*(N-x2) + (N-y1)*(N-y2) - (N - max x1 y1)*(N - max x2 y2) ≤ (6-4*Real.sqrt 2)*N^2 ∨
    (¬ (y1 ≤ x1 ∧ y2 ≤ x2) ∧ x1*x2 + (N-y1)*(N-y2) ≤ (6-4*Real.sqrt 2)*N^2) ∨
    (¬ (x1 ≤ y1 ∧ x2 ≤ y2) ∧ (N-x1)*(N-x2) + y1*y2 ≤ (6-4*Real.sqrt 2)*N^2) := by
  have hN : 0 < N := by linarith
  by_cases hA : x1 ≤ y1 ∧ x2 ≤ y2
  · have hnB : ¬ (y1 ≤ x1 ∧ y2 ≤ x2) := by
      rintro ⟨h1, h2⟩
      rcases hne with h | h
      · exact h (le_antisymm hA.1 h1)
      · exact h (le_antisymm hA.2 h2)
    rw [min_eq_left hA.1, min_eq_left hA.2, max_eq_right hA.1, max_eq_right hA.2]
    rcases ro_comp_h N x1 x2 y1 y2 hN hx1.le hx1'.le hx2.le hx2'.le hy1.le hy1'.le hy2.le hy2'.le
      with k | k | k
    · left; linarith [k]
    · right; left; linarith [k]
    · right; right; left; exact ⟨hnB, by linarith [k]⟩
  by_cases hB : y1 ≤ x1 ∧ y2 ≤ x2
  · rw [min_eq_right hB.1, min_eq_right hB.2, max_eq_left hB.1, max_eq_left hB.2]
    rcases ro_comp_h N y1 y2 x1 x2 hN hy1.le hy1'.le hy2.le hy2'.le hx1.le hx1'.le hx2.le hx2'.le
      with k | k | k
    · left; linarith [k]
    · right; left; linarith [k]
    · right; right; right; exact ⟨hA, by linarith [k]⟩
  by_cases hC : x1 ≤ y1
  · have hj : y2 ≤ x2 := by
      by_contra hc
      push_neg at hc
      exact hA ⟨hC, hc.le⟩
    rw [min_eq_left hC, min_eq_right hj, max_eq_right hC, max_eq_left hj]
    rcases ro_cross_h N x1 x2 y1 y2 hN hx1.le hC hy1'.le hy2.le hj hx2'.le with k | k | k | k
    · left; linarith [k]
    · right; left; linarith [k]
    · right; right; left; exact ⟨hB, by linarith [k]⟩
    · right; right; right; exact ⟨hA, by linarith [k]⟩
  · push_neg at hC
    have hj : x2 ≤ y2 := by
      by_contra hc
      push_neg at hc
      exact hB ⟨hC.le, hc.le⟩
    rw [min_eq_right hC.le, min_eq_left hj, max_eq_left hC.le, max_eq_right hj]
    rcases ro_cross_h N y1 y2 x1 x2 hN hy1.le hC.le hx1'.le hx2.le hj hy2'.le with k | k | k | k
    · left; linarith [k]
    · right; left; linarith [k]
    · right; right; right; exact ⟨hA, by linarith [k]⟩
    · right; right; left; exact ⟨hB, by linarith [k]⟩

theorem real_upper (n : Nat) (hn : 2 ≤ n) : ∃ m : Nat, 1 ≤ m ∧ 2*m < n+1 ∧
    (6-4*Real.sqrt 2)*((n:ℝ)+1)^2 - 2*((n:ℝ)+1) ≤ ((n:ℝ)+1-m)^2 ∧
    (6-4*Real.sqrt 2)*((n:ℝ)+1)^2 - 2*((n:ℝ)+1) ≤ 2*(m:ℝ)^2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = Nat.sqrt (2*(n+1)^2) := ⟨_, rfl⟩
  have hS1 : S*S ≤ 2*(n+1)^2 := by rw [hS]; exact Nat.sqrt_le _
  have hS2 : 2*(n+1)^2 < (S+1)*(S+1) := by rw [hS]; exact Nat.lt_succ_sqrt _
  have hSN : n+1+1 ≤ S := by
    rw [hS]; apply Nat.le_sqrt.2; nlinarith
  refine ⟨S - (n+1), by omega, ?_, ?_⟩
  · by_contra hc
    have : 3*(n+1) ≤ 2*S := by omega
    nlinarith
  have hm : ((S - (n+1) : Nat) : ℝ) = (S:ℝ) - ((n:ℝ)+1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hm]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n:ℝ)+1 := ⟨_, rfl⟩
  rw [← hN]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt 2 := ⟨_, rfl⟩
  rw [← hs]
  have s2 : s*s = 2 := by rw [hs]; exact Real.mul_self_sqrt (by norm_num)
  have s0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg 2
  have hs14 : 1.4 < s := by nlinarith
  have hs15 : s < 1.5 := by nlinarith
  have hN3 : 3 ≤ N := by
    rw [hN]; have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hS1' : (S:ℝ)*S ≤ 2*N^2 := by
    rw [hN]; exact_mod_cast hS1
  have hS2' : 2*N^2 < ((S:ℝ)+1)*((S:ℝ)+1) := by
    rw [hN]; exact_mod_cast hS2
  have hS0 : (0:ℝ) ≤ S := Nat.cast_nonneg _
  have hsN : s^2*N^2 = 2*N^2 := by rw [show s^2 = s*s by ring, s2]
  have hle : (S:ℝ) ≤ s*N := by
    by_contra h
    push Not at h
    have hT : 0 ≤ s*N := by positivity
    nlinarith
  have hge : s*N < (S:ℝ)+1 := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨?_, ?_⟩
  · have h4 : 0 ≤ 4*N - S - s*N := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hle) h4]
  · have h1 : 0 ≤ (S:ℝ) - N - ((s-1)*N - 1) := by nlinarith
    have h2 : 0 ≤ (S:ℝ) - N + ((s-1)*N - 1) := by nlinarith
    nlinarith [mul_nonneg h1 h2]

theorem up_arith (r S K D : Nat) (hKD : K ≤ D) (hKS : K ≤ S) : 3 + r*S ≤ 3 + r*(S-K) + r*D := by
  obtain ⟨e, rfl⟩ : ∃ e, S = K + e := ⟨S - K, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have := Nat.mul_le_mul_left r hKD
  nlinarith

theorem upper_exists (b t z : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t) :
    ∃ q, (∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ Works2 b t z J V a full fits u v q) ∧
      (q : ℝ) ≤ (((2*t+z-3 : Nat) : ℝ))*(((b+1 : Nat) : ℝ)^2-(6-4*Real.sqrt 2)*(((b+1 : Nat) : ℝ)+1)^2
        +2*(((b+1 : Nat) : ℝ)+1))+3 := by
  have hb := H.1
  have hJ := H.2.1
  obtain ⟨m, hm1, hm2, hA, hB⟩ := real_upper (b+1) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 2*t+z-3 := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨A, hAd⟩ : ∃ A, A = b+1-k := ⟨_, rfl⟩
  have eII : dII (b+1) k k (b-k) (b-k) = A*A := by
    unfold dII
    rw [Nat.min_eq_left (by omega : k ≤ b - k), Nat.add_sub_cancel_left,
      show b-k+1 = A by omega]
  have eOO : dOO (b+1) k k (b-k) (b-k) = A*A := by
    unfold dOO
    rw [Nat.max_eq_right (by omega : k ≤ b - k), Nat.add_sub_cancel, show b+1-k = A by omega]
  have eIO : dIO (b+1) k k (b-k) (b-k) = 2*((k+1)*(k+1)) := by
    unfold dIO
    rw [show b+1-(b-k) = k+1 by omega]
    ring
  obtain ⟨K, hK⟩ : ∃ K, K = min (A*A) (2*((k+1)*(k+1))) := ⟨_, rfl⟩
  have hKA : K ≤ A*A := by rw [hK]; exact min_le_left _ _
  have hKB : K ≤ 2*((k+1)*(k+1)) := by rw [hK]; exact min_le_right _ _
  have hKS : K ≤ (b+1)^2 := by
    have : A*A ≤ (b+1)*(b+1) := Nat.mul_le_mul (by omega) (by omega)
    rw [sq]; omega
  have hu : (b+3+k, b+3+k) ∈ J := (hJ _).2 ⟨by omega, by omega, by omega, by omega⟩
  have hv : (b+3+(b-k), b+3+(b-k)) ∈ J := (hJ _).2 ⟨by omega, by omega, by omega, by omega⟩
  have huv : (b+3+k, b+3+k) ≠ (b+3+(b-k), b+3+(b-k)) := by
    intro e
    have := congrArg Prod.fst e
    simp only at this
    omega
  refine ⟨3 + r*((b+1)^2 - K), ⟨_, hu, _, hv, huv, ?_⟩, ?_⟩
  · rw [hr]
    apply works2_upper b t z _ J V a full fits H ht k k (b-k) (b-k) (by omega) (by omega) (by omega) (by omega)
    · rw [← hr, eII]; exact up_arith r _ K _ hKA hKS
    · rw [← hr, eOO]; exact up_arith r _ K _ hKA hKS
    · intro _; rw [← hr, eIO]; exact up_arith r _ K _ hKB hKS
    · intro h; exact absurd ⟨by omega, by omega⟩ h
  · have hr0 : (0:ℝ) ≤ (r:ℝ) := Nat.cast_nonneg _
    have hKr : (6-4*Real.sqrt 2)*(((b+1 : Nat) : ℝ)+1)^2 - 2*(((b+1 : Nat) : ℝ)+1) ≤ (K:ℝ) := by
      rw [hK, Nat.cast_min]
      refine le_min ?_ ?_
      · have e : ((A*A : Nat) : ℝ) = (((b+1 : Nat) : ℝ)+1-((k+1 : Nat) : ℝ))^2 := by
          rw [hAd, Nat.cast_mul, Nat.cast_sub (by omega)]
          push_cast; ring
        rw [e]; exact hA
      · have e : ((2*((k+1)*(k+1)) : Nat) : ℝ) = 2*((k+1 : Nat) : ℝ)^2 := by
          push_cast; ring
        rw [e]; exact hB
    have hq : (((3 + r*((b+1)^2 - K)) : Nat) : ℝ) = 3 + (r:ℝ)*((((b+1 : Nat) : ℝ))^2 - (K:ℝ)) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hKS]
      push_cast; ring
    rw [hq]
    nlinarith [mul_le_mul_of_nonneg_left hKr hr0]

theorem cast_dII (n i1 i2 j1 j2 : Nat) :
    ((dII n i1 i2 j1 j2 : Nat) : ℝ) = ((i1:ℝ)+1)*((i2:ℝ)+1) + ((j1:ℝ)+1)*((j2:ℝ)+1)
      - min ((i1:ℝ)+1) ((j1:ℝ)+1) * min ((i2:ℝ)+1) ((j2:ℝ)+1) := by
  unfold dII
  have hle : (min i1 j1 + 1)*(min i2 j2 + 1) ≤ (i1+1)*(i2+1) + (j1+1)*(j2+1) :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) (Nat.le_add_right _ _)
  rw [Nat.cast_sub hle, min_add_add_right, min_add_add_right]
  push_cast
  ring

theorem cast_dOO (n i1 i2 j1 j2 : Nat) (h1 : i1 < n) (h2 : i2 < n) (h3 : j1 < n) (h4 : j2 < n) :
    ((dOO n i1 i2 j1 j2 : Nat) : ℝ) = ((n:ℝ)+1-((i1:ℝ)+1))*((n:ℝ)+1-((i2:ℝ)+1))
      + ((n:ℝ)+1-((j1:ℝ)+1))*((n:ℝ)+1-((j2:ℝ)+1))
      - ((n:ℝ)+1 - max ((i1:ℝ)+1) ((j1:ℝ)+1)) * ((n:ℝ)+1 - max ((i2:ℝ)+1) ((j2:ℝ)+1)) := by
  unfold dOO
  have hle : (n - max i1 j1)*(n - max i2 j2) ≤ (n-i1)*(n-i2) + (n-j1)*(n-j2) :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) (Nat.le_add_right _ _)
  have e1 : ((n - i1 : Nat) : ℝ) = (n:ℝ) - i1 := Nat.cast_sub (by omega)
  have e2 : ((n - i2 : Nat) : ℝ) = (n:ℝ) - i2 := Nat.cast_sub (by omega)
  have e3 : ((n - j1 : Nat) : ℝ) = (n:ℝ) - j1 := Nat.cast_sub (by omega)
  have e4 : ((n - j2 : Nat) : ℝ) = (n:ℝ) - j2 := Nat.cast_sub (by omega)
  have e5 : ((n - max i1 j1 : Nat) : ℝ) = (n:ℝ) - max (i1:ℝ) (j1:ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_max]
  have e6 : ((n - max i2 j2 : Nat) : ℝ) = (n:ℝ) - max (i2:ℝ) (j2:ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_max]
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, e1, e2, e3, e4, e5, e6,
    max_add_add_right, max_add_add_right]
  ring

theorem cast_dIO (n i1 i2 j1 j2 : Nat) (h3 : j1 < n) (h4 : j2 < n) :
    ((dIO n i1 i2 j1 j2 : Nat) : ℝ) = ((i1:ℝ)+1)*((i2:ℝ)+1)
      + ((n:ℝ)+1-((j1:ℝ)+1))*((n:ℝ)+1-((j2:ℝ)+1)) := by
  unfold dIO
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

theorem cast_dOI (n i1 i2 j1 j2 : Nat) (h1 : i1 < n) (h2 : i2 < n) :
    ((dOI n i1 i2 j1 j2 : Nat) : ℝ) = ((n:ℝ)+1-((i1:ℝ)+1))*((n:ℝ)+1-((i2:ℝ)+1))
      + ((j1:ℝ)+1)*((j2:ℝ)+1) := by
  unfold dOI
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

theorem lower_all (b t z q : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (ht : 2 ≤ t)
    (u v : Nat × Nat) (hu : u ∈ J) (hv : v ∈ J) (huv : u ≠ v)
    (hw : Works2 b t z J V a full fits u v q) :
    (((2*t+z-3 : Nat) : ℝ))*(((b+1 : Nat) : ℝ)^2-(6-4*Real.sqrt 2)*(((b+1 : Nat) : ℝ)+1)^2)+2 ≤ (q : ℝ) := by
  have hJ := H.2.1
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  have hu' := (hJ _).1 hu
  have hv' := (hJ _).1 hv
  simp only at hu' hv'
  obtain ⟨i1, rfl⟩ : ∃ i, u1 = b+3+i := ⟨u1 - (b+3), by omega⟩
  obtain ⟨i2, rfl⟩ : ∃ i, u2 = b+3+i := ⟨u2 - (b+3), by omega⟩
  obtain ⟨j1, rfl⟩ : ∃ i, v1 = b+3+i := ⟨v1 - (b+3), by omega⟩
  obtain ⟨j2, rfl⟩ : ∃ i, v2 = b+3+i := ⟨v2 - (b+3), by omega⟩
  have hne : (i1:ℝ)+1 ≠ (j1:ℝ)+1 ∨ (i2:ℝ)+1 ≠ (j2:ℝ)+1 := by
    by_contra hc
    push Not at hc
    have e1 : i1 = j1 := by have := hc.1; exact_mod_cast (by linarith : (i1:ℝ) = j1)
    have e2 : i2 = j2 := by have := hc.2; exact_mod_cast (by linarith : (i2:ℝ) = j2)
    exact huv (by rw [e1, e2])
  obtain ⟨LII, LOO, LIO, LOI⟩ := works2_lower b t z q J V a full fits H ht i1 i2 j1 j2
    (by omega) (by omega) (by omega) (by omega) hw
  obtain ⟨r, hr⟩ : ∃ r, r = 2*t+z-3 := ⟨_, rfl⟩
  rw [← hr] at LII LOO LIO LOI ⊢
  have hr0 : (0:ℝ) ≤ (r:ℝ) := Nat.cast_nonneg _
  have c1 : (i1:ℝ) ≤ b := by exact_mod_cast (by omega : i1 ≤ b)
  have c2 : (i2:ℝ) ≤ b := by exact_mod_cast (by omega : i2 ≤ b)
  have c3 : (j1:ℝ) ≤ b := by exact_mod_cast (by omega : j1 ≤ b)
  have c4 : (j2:ℝ) ≤ b := by exact_mod_cast (by omega : j2 ≤ b)
  have p1 : (0:ℝ) ≤ i1 := Nat.cast_nonneg _
  have p2 : (0:ℝ) ≤ i2 := Nat.cast_nonneg _
  have p3 : (0:ℝ) ≤ j1 := Nat.cast_nonneg _
  have p4 : (0:ℝ) ≤ j2 := Nat.cast_nonneg _
  have hn : ((b+1 : Nat) : ℝ) = (b:ℝ) + 1 := by push_cast; ring
  have R := real_lower (((b+1 : Nat) : ℝ)+1) ((i1:ℝ)+1) ((i2:ℝ)+1) ((j1:ℝ)+1) ((j2:ℝ)+1)
    (by linarith) (by rw [hn]; linarith) (by linarith) (by rw [hn]; linarith)
    (by linarith) (by rw [hn]; linarith) (by linarith) (by rw [hn]; linarith) hne
  have key : ∀ D : Nat, 2 + r*(b+1)^2 ≤ q + r*D →
      (D:ℝ) ≤ (6-4*Real.sqrt 2)*(((b+1 : Nat) : ℝ)+1)^2 →
      (r:ℝ)*(((b+1 : Nat) : ℝ)^2-(6-4*Real.sqrt 2)*(((b+1 : Nat) : ℝ)+1)^2)+2 ≤ (q : ℝ) := by
    intro D hD hDr
    have hD' : (2:ℝ) + (r:ℝ)*(((b+1 : Nat) : ℝ))^2 ≤ (q:ℝ) + (r:ℝ)*(D:ℝ) := by exact_mod_cast hD
    nlinarith [mul_le_mul_of_nonneg_left hDr hr0]
  rcases R with R | R | R | R
  · exact key _ LII (by rw [cast_dII]; exact R)
  · exact key _ LOO (by rw [cast_dOO _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]; exact R)
  · obtain ⟨hc, R⟩ := R
    refine key _ (LIO ?_) (by rw [cast_dIO _ _ _ _ _ (by omega) (by omega)]; exact R)
    intro h; apply hc
    constructor
    · have : (j1:ℝ) ≤ i1 := by exact_mod_cast h.1
      linarith
    · have : (j2:ℝ) ≤ i2 := by exact_mod_cast h.2
      linarith
  · obtain ⟨hc, R⟩ := R
    refine key _ (LOI ?_) (by rw [cast_dOI _ _ _ _ _ (by omega) (by omega)]; exact R)
    intro h; apply hc
    constructor
    · have : (i1:ℝ) ≤ j1 := by exact_mod_cast h.1
      linarith
    · have : (i2:ℝ) ≤ j2 := by exact_mod_cast h.2
      linarith

theorem counting2 (b : Nat) (J V : Finset (Nat × Nat)) (a full : Nat → Nat → Fin 3)
    (fits : (Nat → Nat → Fin 3) → Prop) (H : Hyp b J V a full fits) (t z : Nat) (ht : 2 ≤ t) :
    ∃ opt : Nat, (∀ q, (∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ Works2 b t z J V a full fits u v q) ↔ opt ≤ q) ∧
      (((2*t+z-3 : Nat) : ℝ))*(((b+1 : Nat) : ℝ)^2-(6-4*Real.sqrt 2)*(((b+1 : Nat) : ℝ)+1)^2)+2
        ≤ (opt : ℝ) ∧
      (opt : ℝ) ≤ (((2*t+z-3 : Nat) : ℝ))*(((b+1 : Nat) : ℝ)^2-(6-4*Real.sqrt 2)*(((b+1 : Nat) : ℝ)+1)^2
        +2*(((b+1 : Nat) : ℝ)+1))+3 := by
  obtain ⟨q0, hW0, hq0⟩ := upper_exists b t z J V a full fits H ht
  have mono : ∀ q q', (∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ Works2 b t z J V a full fits u v q) → q ≤ q' →
      (∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ Works2 b t z J V a full fits u v q') := by
    rintro q q' ⟨u, hu, v, hv, huv, P, hPJ, hlen, hsep⟩ hqq
    exact ⟨u, hu, v, hv, huv, P, hPJ, fun f hf => le_trans (hlen f hf) hqq, hsep⟩
  have low : ∀ q, (∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ Works2 b t z J V a full fits u v q) →
      (((2*t+z-3 : Nat) : ℝ))*(((b+1 : Nat) : ℝ)^2-(6-4*Real.sqrt 2)*(((b+1 : Nat) : ℝ)+1)^2)+2
        ≤ (q : ℝ) := by
    rintro q ⟨u, hu, v, hv, huv, hw⟩
    exact lower_all b t z q J V a full fits H ht u v hu hv huv hw
  classical
  let W : Nat → Prop := fun q => ∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ Works2 b t z J V a full fits u v q
  have hex : ∃ q, W q := ⟨q0, hW0⟩
  refine ⟨Nat.find hex, fun q => ⟨fun hq => Nat.find_min' hex hq,
    fun hq => mono _ _ (Nat.find_spec hex) hq⟩, low _ (Nat.find_spec hex), ?_⟩
  exact le_trans (by exact_mod_cast Nat.find_min' hex hW0) hq0

theorem main_core2 (b : Nat) (hb : 0 < b) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s : Nat := 2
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
  let X := Nat × Nat
  ∃ a full : C, proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
     fits full ∧ (∀ v ∈ J, a v.1 v.2 ≠ full v.1 v.2) ∧
     (∀ f : C, fits f → wind f = wind a) ∧
     ∀ t z : Nat, 2 ≤ t →
       let spent := fun (f : C) =>
         (if f p p = a p p then 0 else 1) + (if f (p+b) (p+b) = full (p+b) (p+b) then 0 else 1)
       let works := fun (q : Nat) =>
         ∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ ∃ P : Fin 3 × Fin 3 → List X,
           (∀ o, ∀ w ∈ P o, w ∈ J) ∧
           (let obs := fun (f : C) => (f u.1 u.2, f v.1 v.2)
            let legal := fun (f : C) (y : List (Option (Fin 3))) =>
              let bank := P (obs f)
              let word := bank.map (fun w => f w.1 w.2)
              y.length = bank.length ∧
                (y.filter (fun w => decide (w = none))).length ≤ z ∧
                spent f + ((y.zip word).filter (fun w => decide (w.1 ≠ none ∧ w.1 ≠ some w.2))).length ≤ t
            (∀ f : C, fits f → 2+(P (obs f)).length ≤ q) ∧
            ∀ (f g : C) (y : List (Option (Fin 3))), fits f → fits g → obs f = obs g →
              legal f y → legal g y → agree V f g)
       let r : ℝ := ((2*t+z-3 : Nat) : ℝ)
       let side : ℝ := n
       let g : ℝ := 6-4*Real.sqrt 2
       ∃ opt : Nat, (∀ q, works q ↔ opt ≤ q) ∧
         r*(side^2-g*(side+1)^2)+2 ≤ (opt : ℝ) ∧
         (opt : ℝ) ≤ r*(side^2-g*(side+1)^2+2*(side+1))+3)) := by
  obtain ⟨hA, hAff, hfull, hne, hwind, h1, h2, h3⟩ := structure_main b hb
  intro s p D F C band border V affine proper step dx dy wind agree J n X
  refine ⟨aC b, fullC b, hA, hAff, ?_⟩
  intro fits
  refine ⟨hfull, hne, hwind, ?_⟩
  intro t z ht
  have hJ : ∀ v : Nat × Nat, v ∈ J ↔ (b+3 ≤ v.1 ∧ v.1 ≤ b+3+b ∧ b+3 ≤ v.2 ∧ v.2 ≤ b+3+b) := by
    intro v
    simp only [J, V, band, border, D, s, p, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hv1, hv2⟩, _⟩, hb1, hb2, hn1, hn2⟩
      have e1 := (modlem b v.1).1 ⟨hb1, hn1⟩
      have e2 := (modlem b v.2).1 ⟨hb2, hn2⟩
      omega
    · rintro ⟨q1, q2, q3, q4⟩
      have e1 := (modlem b v.1).2 ⟨q1, q2⟩
      have e2 := (modlem b v.2).2 ⟨q3, q4⟩
      exact ⟨⟨⟨by omega, by omega⟩, Or.inl e1.1⟩, e1.1, e2.1, e1.2, e2.2⟩
  have h4 : ∀ f g, fits f → fits g → (∀ v ∈ J, f v.1 v.2 = g v.1 v.2) →
      ∀ v ∈ V, f v.1 v.2 = g v.1 v.2 := by
    intro f g hf hg hfg v hv
    by_cases hvJ : v ∈ J
    · exact hfg v hvJ
    · rw [hf.2 v (by
          let _i : ∀ P : Prop, Decidable P := Classical.propDecidable
          exact Finset.mem_sdiff.2 ⟨hv, hvJ⟩),
        hg.2 v (by
          let _i : ∀ P : Prop, Decidable P := Classical.propDecidable
          exact Finset.mem_sdiff.2 ⟨hv, hvJ⟩)]
  have hJV : J ⊆ V := by
    let _i : ∀ P : Prop, Decidable P := Classical.propDecidable
    exact Finset.filter_subset _ _
  have H : Hyp b J V (aC b) (fullC b) fits := ⟨hb, hJ, hJV, hne, h1, h2, h3, h4⟩
  exact counting2 b J V (aC b) (fullC b) fits H t z ht

end PEqualNP.Outside.L_lib_2374

theorem PEqualNP.Outside.L_lib_2374 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ b : Nat, 0 < b →
  let s : Nat := 2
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
  let X := Nat × Nat
  ∃ a full : C, proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
     fits full ∧ (∀ v ∈ J, a v.1 v.2 ≠ full v.1 v.2) ∧
     (∀ f : C, fits f → wind f = wind a) ∧
     ∀ t z : Nat, 2 ≤ t →
       let spent := fun (f : C) =>
         (if f p p = a p p then 0 else 1) + (if f (p+b) (p+b) = full (p+b) (p+b) then 0 else 1)
       let works := fun (q : Nat) =>
         ∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ ∃ P : Fin 3 × Fin 3 → List X,
           (∀ o, ∀ w ∈ P o, w ∈ J) ∧
           (let obs := fun (f : C) => (f u.1 u.2, f v.1 v.2)
            let legal := fun (f : C) (y : List (Option (Fin 3))) =>
              let bank := P (obs f)
              let word := bank.map (fun w => f w.1 w.2)
              y.length = bank.length ∧
                (y.filter (fun w => decide (w = none))).length ≤ z ∧
                spent f + ((y.zip word).filter (fun w => decide (w.1 ≠ none ∧ w.1 ≠ some w.2))).length ≤ t
            (∀ f : C, fits f → 2+(P (obs f)).length ≤ q) ∧
            ∀ (f g : C) (y : List (Option (Fin 3))), fits f → fits g → obs f = obs g →
              legal f y → legal g y → agree V f g)
       let r : ℝ := ((2*t+z-3 : Nat) : ℝ)
       let side : ℝ := n
       let g : ℝ := 6-4*Real.sqrt 2
       ∃ opt : Nat, (∀ q, works q ↔ opt ≤ q) ∧
         r*(side^2-g*(side+1)^2)+2 ≤ (opt : ℝ) ∧
         (opt : ℝ) ≤ r*(side^2-g*(side+1)^2+2*(side+1))+3)) := by
  intro b hb
  exact PEqualNP.Outside.L_lib_2374.main_core2 b hb
