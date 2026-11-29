import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int

namespace PEqualNP.Outside.L_lib_2254

def ink (z : Int) : Fin 3 := Fin.ofNat 3 (z % 3).toNat
noncomputable def step (a b : Fin 3) : Int :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  if (a.val+1) % 3 = b.val then 1 else -1

lemma ink_val (z : Int) : ((ink z).val : Int) = z % 3 := by
  have h₀ : 0 ≤ z % 3 := Int.emod_nonneg _ (by decide)
  have h₁ : z % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  change (((z % 3).toNat % 3 : Nat) : Int) = _
  omega

lemma step_props (a b : Fin 3) (h : a ≠ b) :
    (step a b = 1 ∨ step a b = -1) ∧
    (step a b - ((b.val : Int) - a.val)) % 3 = 0 := by
  have h₀ := a.isLt
  have h₁ := b.isLt
  have h₂ : a.val ≠ b.val := fun eq => h (Fin.ext eq)
  unfold step
  split <;> omega

lemma step_ink {a b : Int} (h : b-a = 1 ∨ b-a = -1) :
    ink a ≠ ink b ∧ step (ink a) (ink b) = b-a := by
  have h₀ := ink_val a
  have h₁ := ink_val b
  have ne : ink a ≠ ink b := by
    intro eq
    rw [eq] at h₀
    omega
  have := step_props _ _ ne
  exact ⟨ne, by omega⟩

lemma ink_translate {a b : Int} (h : (a-b) % 3 = 0) : ink a = ink b := by
  apply Fin.ext
  have h₀ := ink_val a
  have h₁ := ink_val b
  omega

noncomputable def hor (f : Nat → Nat → Fin 3) (x y : Nat) := step (f x y) (f (x+1) y)
noncomputable def ver (f : Nat → Nat → Fin 3) (x y : Nat) := step (f x y) (f x (y+1))

lemma square {f : Nat → Nat → Fin 3} {x y : Nat}
    (h₀ : f x y ≠ f (x+1) y) (h₁ : f (x+1) y ≠ f (x+1) (y+1))
    (h₂ : f x (y+1) ≠ f (x+1) (y+1)) (h₃ : f x y ≠ f x (y+1)) :
    hor f x y + ver f (x+1) y = hor f x (y+1) + ver f x y := by
  have p₀ := step_props _ _ h₀
  have p₁ := step_props _ _ h₁
  have p₂ := step_props _ _ h₂
  have p₃ := step_props _ _ h₃
  unfold hor ver
  omega

def walk (g : Nat → Int) (r : Nat) : Nat → Int
  | 0 => 0
  | n+1 => walk g r n + g (r+n)

lemma walk_add (g : Nat → Int) (r m n : Nat) :
    walk g r (m+n) = walk g r m + walk g (r+m) n := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    change walk g r (m+n) + g (r+(m+n)) = walk g r m + (walk g (r+m) n + g (r+m+n))
    rw [ih, Nat.add_assoc r m n, add_assoc]

lemma walk_bounds {g : Nat → Int} {r n : Nat}
    (h : ∀ i < n, g (r+i) = 1 ∨ g (r+i) = -1) :
    |walk g r n| ≤ n ∧ (walk g r n - n) % 2 = 0 := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have p := h n (by omega)
    obtain ⟨p₀,p₁⟩ := ih (fun i hi => h i (by omega))
    rw [abs_le] at p₀ ⊢
    simp only [walk, Nat.cast_succ]
    omega

lemma walk_color (f : Nat → Fin 3) (r n : Nat)
    (h : ∀ i < n, f (r+i) ≠ f (r+i+1)) :
    (walk (fun i => step (f i) (f (i+1))) r n -
      ((f (r+n)).val - ((f r).val : Int))) % 3 = 0 := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have p := (step_props _ _ (h n (by omega))).2
    have q := ih (fun i hi => h i (by omega))
    change (walk (fun i => step (f i) (f (i+1))) r n + step (f (r+n)) (f (r+n+1)) - _ ) % 3 = 0
    change (step (f (r+n)) (f (r+n+1)) - (((f (r+n+1)).val : Int) - (f (r+n)).val)) % 3 = 0 at p
    change (_ - ((f (r+n+1)).val - ((f r).val : Int))) % 3 = 0
    omega

lemma walk_strip {f : Nat → Nat → Fin 3} {x r n : Nat}
    (h : ∀ i < n, hor f x (r+i) + ver f (x+1) (r+i) =
      hor f x (r+i+1) + ver f x (r+i)) :
    walk (ver f (x+1)) r n - walk (ver f x) r n =
      hor f x (r+n) - hor f x r := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have p := h n (by omega)
    have q := ih (fun i hi => h i (by omega))
    change walk (ver f (x+1)) r n + ver f (x+1) (r+n) -
      (walk (ver f x) r n + ver f x (r+n)) = hor f x (r+n+1) - hor f x r
    omega

lemma walk_sum (g : Nat → Int) (n : Nat) :
    walk g 0 n = ∑ i : Fin n, g i.val := by
  induction n with
  | zero => simp [walk]
  | succ n ih => simp [walk, ih, Fin.sum_univ_castSucc]

lemma walk_eq_of_steps {g h : Nat → Int} {r n : Nat}
    (he : ∀ i < n, g (r+i) = h (r+i)) : walk g r n = walk h r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, walk, he n (by omega), ih (fun i hi => he i (by omega))]

lemma walk_diff (h : Nat → Int) (r n : Nat) :
    walk (fun i => h (i+1) - h i) r n = h (r+n) - h r := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    change walk (fun i => h (i+1) - h i) r n + (h (r+n+1) - h (r+n)) = _
    rw [ih]
    change h (r+n) - h r + (h (r+n+1) - h (r+n)) = h (r+n+1) - h r
    omega

lemma left_up {f : Nat → Fin 3} {d : Nat} {pin : Nat → Prop}
    (p₀ : pin 0) (pd : pin d)
    (lock : ∀ y, 0 < y → y+1 < d → pin y ∨ pin (y+1))
    (hp : ∀ y ≤ d, pin y → f y = ink y)
    (hv : ∀ y < d, f y ≠ f (y+1)) :
    ∀ y < d, step (f y) (f (y+1)) = 1 := by
  have short : ∀ r n : Nat, r+n ≤ d → n ≤ 2 → pin r → pin (r+n) →
      walk (fun i => step (f i) (f (i+1))) r n = n := by
    intro r n hrd hn ha hb
    have hm := walk_color f r n (fun i hi => hv _ (by omega))
    rw [hp r (by omega) ha, hp (r+n) hrd hb, ink_val, ink_val, Nat.cast_add] at hm
    have ⟨hl, hpar⟩ := walk_bounds (g := fun i => step (f i) (f (i+1))) (r := r) (n := n)
      (fun i hi => (step_props _ _ (hv (r+i) (by omega))).1)
    rw [abs_le] at hl
    omega
  intro y hy
  have pair : pin y ∨ pin (y+1) := by
    by_cases h₀ : y = 0
    · exact Or.inl (h₀ ▸ p₀)
    by_cases h₁ : y+1 = d
    · exact Or.inr (h₁ ▸ pd)
    exact lock y (by omega) (by omega)
  by_cases ha : pin y
  · by_cases hb : pin (y+1)
    · simpa [walk] using short y 1 (by omega) (by decide) ha hb
    · have he : y+2 ≤ d := by
        by_contra h
        exact hb ((show y+1 = d by omega) ▸ pd)
      have hc : pin (y+2) := by
        by_cases hh : y+2 = d
        · exact hh ▸ pd
        exact (lock (y+1) (by omega) (by omega)).resolve_left hb
      have equ := short y 2 he (by decide) ha hc
      simp only [walk, Nat.add_zero, zero_add, Nat.cast_ofNat] at equ
      change step (f y) (f (y+1)) + step (f (y+1)) (f (y+2)) = (2 : Int) at equ
      have hs := (step_props _ _ (hv (y+1) (by omega))).1
      exact (show ∀ u v : Int, u+v = 2 → (v = 1 ∨ v = -1) →
        (u = 1 ∨ u = -1) → u = 1 by intro u v e p q; omega) _ _ equ hs
          (step_props _ _ (hv y hy)).1
  · have hb := pair.resolve_left ha
    have he : 0 < y := by
      by_contra h
      exact ha ((show y = 0 by omega) ▸ p₀)
    obtain ⟨r, rfl⟩ : ∃ r, y = r+1 := ⟨y-1, by omega⟩
    have hc : pin r := by
      by_cases hh : r = 0
      · exact hh ▸ p₀
      exact (lock r (by omega) (by omega)).resolve_right ha
    have equ := short r 2 (by omega) (by decide) hc hb
    simp only [walk, Nat.add_zero, zero_add, Nat.cast_ofNat] at equ
    change step (f r) (f (r+1)) + step (f (r+1)) (f (r+1+1)) = (2 : Int) at equ
    have hs := (step_props _ _ (hv r (by omega))).1
    exact (show ∀ u v : Int, u+v = 2 → (u = 1 ∨ u = -1) →
      (v = 1 ∨ v = -1) → v = 1 by intro u v e p q; omega) _ _ equ hs
        (step_props _ _ (hv (r+1) hy)).1

def retained (hole : Bool) (c x y : Nat) : Prop := hole = false ∨ x ≠ c ∨ y ≠ c

def proper (d c : Nat) (hole : Bool) (f : Nat → Nat → Fin 3) : Prop :=
  (∀ x y, x < d → y ≤ d → retained hole c x y → retained hole c (x+1) y →
    f x y ≠ f (x+1) y) ∧
  (∀ x y, x ≤ d → y < d → retained hole c x y → retained hole c x (y+1) →
    f x y ≠ f x (y+1))

lemma strip {d c x r n : Nat} {hole : Bool} {f : Nat → Nat → Fin 3}
    (hf : proper d c hole f) (hx : x < d) (hr : r+n ≤ d)
    (hk : ∀ u v, x ≤ u → u ≤ x+1 → r ≤ v → v ≤ r+n → retained hole c u v) :
    walk (ver f (x+1)) r n - walk (ver f x) r n =
      hor f x (r+n) - hor f x r := by
  apply walk_strip
  intro i hi
  apply square
  · exact hf.1 _ _ hx (by omega) (hk _ _ (by omega) (by omega) (by omega) (by omega))
      (hk _ _ (by omega) (by omega) (by omega) (by omega))
  · exact hf.2 _ _ (by omega) (by omega) (hk _ _ (by omega) (by omega) (by omega) (by omega))
      (hk _ _ (by omega) (by omega) (by omega) (by omega))
  · exact hf.1 _ _ hx (by omega) (hk _ _ (by omega) (by omega) (by omega) (by omega))
      (hk _ _ (by omega) (by omega) (by omega) (by omega))
  · exact hf.2 _ _ (by omega) (by omega) (hk _ _ (by omega) (by omega) (by omega) (by omega))
      (hk _ _ (by omega) (by omega) (by omega) (by omega))

noncomputable def score (f : Nat → Nat → Fin 3) (d : Nat) (a b : Nat → Int) (x : Nat) :
    Int := walk (ver f x) 0 d - (b x - a x)

lemma score_step {d c x : Nat} {hole : Bool} {f : Nat → Nat → Fin 3}
    {a b : Nat → Int} (hf : proper d c hole f) (hx : x < d)
    (ha : ∀ z ≤ d, f z 0 = ink (a z))
    (hb : ∀ z ≤ d, f z d = ink (b z))
    (sa : ∀ z < d, a (z+1)-a z = 1 ∨ a (z+1)-a z = -1)
    (sb : ∀ z < d, b (z+1)-b z = 1 ∨ b (z+1)-b z = -1)
    (hk : ∀ u v, x ≤ u → u ≤ x+1 → retained hole c u v) :
    score f d a b (x+1) = score f d a b x := by
  have h := strip hf hx (r := 0) (n := d) (by omega) (fun u v hu hu' _ _ => hk u v hu hu')
  simp only [Nat.zero_add] at h
  unfold hor at h
  rw [ha x (by omega), ha (x+1) (by omega), hb x (by omega), hb (x+1) (by omega),
      (step_ink (sa x hx)).2, (step_ink (sb x hx)).2] at h
  unfold score
  omega

lemma eq_from_steps (g : Nat → Int) {a b : Nat} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b → g (x+1) = g x) : g b = g a := by
  obtain ⟨n, rfl⟩ : ∃ n, b = a+n := ⟨b-a, by omega⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, h (a+n) (by omega) (by omega)]
    exact ih (by omega) (fun x hx hx' => h x hx (by omega))

lemma walk_ver_bounds {d c x r n : Nat} {hole : Bool} {f : Nat → Nat → Fin 3}
    (hf : proper d c hole f) (hx : x ≤ d) (hr : r+n ≤ d) (hn : x ≠ c) :
    |walk (ver f x) r n| ≤ n ∧ (walk (ver f x) r n - n) % 2 = 0 := by
  apply walk_bounds
  intro i hi
  exact (step_props _ _ (hf.2 x (r+i) hx (by omega) (Or.inr (Or.inl hn))
      (Or.inr (Or.inl hn)))).1

lemma bound_around {d c : Nat} {f : Nat → Nat → Fin 3} {a b : Nat → Int}
    (hc : 0 < c) (hcd : c+1 ≤ d) (hf : proper d c true f)
    (ha : ∀ x ≤ d, f x 0 = ink (a x))
    (hb : ∀ x ≤ d, f x d = ink (b x))
    (sa : ∀ x < d, a (x+1)-a x = 1 ∨ a (x+1)-a x = -1)
    (sb : ∀ x < d, b (x+1)-b x = 1 ∨ b (x+1)-b x = -1) :
    |score f d a b (c+1) - score f d a b (c-1)| ≤ 8 := by
  let r := c-1
  let n := d-(r+2)
  have e₁ : r+1 = c := by omega
  have e₂ : r+2 = c+1 := by omega
  have ed : r+2+n = d := by omega
  have lower (x : Nat) (hx : x < d) :=
    strip hf hx (r := 0) (n := r) (by omega)
      (fun _ _ _ _ _ hv => Or.inr (Or.inr (by omega)))
  have upper (x : Nat) (hx : x < d) :=
    strip hf hx (r := r+2) (n := n) (by omega)
      (fun _ _ _ _ hv _ => Or.inr (Or.inr (by omega)))
  have l₁ := lower r (by omega)
  have l₂ := lower (r+1) (by omega)
  have u₁ := upper r (by omega)
  have u₂ := upper (r+1) (by omega)
  simp only [Nat.zero_add] at l₁ l₂
  rw [ed] at u₁ u₂
  have boundary (x : Nat) (hx : x < d) :
      hor f x d - hor f x 0 = (b (x+1) - b x) - (a (x+1) - a x) := by
    unfold hor
    rw [ha x (by omega), ha (x+1) (by omega), hb x (by omega), hb (x+1) (by omega),
        (step_ink (sa _ hx)).2, (step_ink (sb _ hx)).2]
  have b₁ := boundary r (by omega)
  have b₂ := boundary (r+1) (by omega)
  have split_walk (x : Nat) : walk (ver f x) 0 d =
      walk (ver f x) 0 r + walk (ver f x) r 2 + walk (ver f x) (r+2) n := by
    conv_lhs => rw [← ed, walk_add, walk_add]
    simp only [Nat.zero_add]
  have horiz (x y : Nat) (hx : x < d) (hy : y ≤ d) (hy' : y ≠ c) :
      -1 ≤ hor f x y ∧ hor f x y ≤ 1 := by
    have h := (step_props _ _ (hf.1 x y hx hy (Or.inr (Or.inr hy'))
      (Or.inr (Or.inr hy')))).1
    unfold hor
    omega
  have v₁ := (walk_ver_bounds hf (x := r) (r := r) (n := 2) (by omega) (by omega) (by omega)).1
  have v₂ := (walk_ver_bounds hf (x := r+2) (r := r) (n := 2) (by omega) (by omega) (by omega)).1
  have h₁ := horiz r r (by omega) (by omega) (by omega)
  have h₂ := horiz (r+1) r (by omega) (by omega) (by omega)
  have h₃ := horiz r (r+2) (by omega) (by omega) (by omega)
  have h₄ := horiz (r+1) (r+2) (by omega) (by omega) (by omega)
  rw [abs_le] at v₁ v₂ ⊢
  rw [← e₂]
  change -(8 : Int) ≤ score f d a b (r+2) - score f d a b r ∧
    score f d a b (r+2) - score f d a b r ≤ 8
  unfold score
  rw [split_walk (r+2), split_walk r]
  change _ ≤ _ ∧ _ ≤ _
  change walk (ver f (r+2)) 0 r - walk (ver f (r+1)) 0 r =
    hor f (r+1) r - hor f (r+1) 0 at l₂
  change walk (ver f (r+2)) (r+2) n - walk (ver f (r+1)) (r+2) n =
    hor f (r+1) d - hor f (r+1) (r+2) at u₂
  change hor f (r+1) d - hor f (r+1) 0 =
    (b (r+2)-b (r+1)) - (a (r+2)-a (r+1)) at b₂
  omega

lemma score_zero_left {d c : Nat} {hole : Bool} {f : Nat → Nat → Fin 3}
    {a b : Nat → Int} {pin : Nat → Prop} (hc : c ≠ 0) (hf : proper d c hole f)
    (p₀ : pin 0) (pd : pin d) (lock : ∀ y, 0 < y → y+1 < d → pin y ∨ pin (y+1))
    (hp : ∀ y ≤ d, pin y → f 0 y = ink y) (ha : a 0 = 0) (hb : b 0 = d) :
    score f d a b 0 = 0 := by
  have up := left_up p₀ pd lock hp (fun y hy =>
    hf.2 0 y (by omega) hy (Or.inr (Or.inl (Ne.symm hc))) (Or.inr (Or.inl (Ne.symm hc))))
  have ww : walk (ver f 0) 0 d = d := by
    calc
      _ = walk (fun y => ((y+1 : Nat) : Int) - y) 0 d := by
        apply walk_eq_of_steps
        intro i hi
        simp only [Nat.zero_add, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
        exact up i hi
      _ = d := by rw [walk_diff]; simp
  simp [score, ha, hb, ww]

lemma score_zero_columns {d c : Nat} {hole : Bool} {f : Nat → Nat → Fin 3}
    {a b : Nat → Int} (hf : proper d c hole f) (hz : score f d a b 0 = 0)
    (ha : ∀ x ≤ d, f x 0 = ink (a x))
    (hb : ∀ x ≤ d, f x d = ink (b x))
    (sa : ∀ x < d, a (x+1)-a x = 1 ∨ a (x+1)-a x = -1)
    (sb : ∀ x < d, b (x+1)-b x = 1 ∨ b (x+1)-b x = -1) :
    ∀ x ≤ d, (x < c ∨ hole = false) → score f d a b x = 0 := by
  intro x hx hh
  rw [← hz]
  apply eq_from_steps _ (Nat.zero_le x)
  intro u _ hu
  apply score_step hf (by omega) ha hb sa sb
  intro m v _ hm
  rcases hh with hh | hh
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl hh

def ramp (r y : Nat) : Int := (y : Int) - 2 * (min 3 (y-r) : Nat)

lemma ramp_step (r y : Nat) :
    ramp r (y+1) - ramp r y = if r ≤ y ∧ y < r+3 then -1 else 1 := by
  unfold ramp
  by_cases h : r ≤ y ∧ y < r+3
  · rw [if_pos h, min_eq_right (by omega), min_eq_right (by omega)]
    omega
  · rw [if_neg h]
    by_cases h' : y < r
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      omega
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      omega

lemma ramp_color (r y : Nat) (h : y ≤ r ∨ r+3 ≤ y) :
    ink (ramp r y) = ink y := by
  apply ink_translate
  unfold ramp
  rcases h with h | h
  · rw [min_eq_right (by omega)]
    omega
  · rw [min_eq_left (by omega)]
    omega

def switch (a b : Int) (t y : Nat) : Int := if y ≤ t then a else b

lemma switch_step (a b : Int) (t y : Nat) :
    switch a b t (y+1) - switch a b t y = if y = t then b-a else 0 := by
  unfold switch
  split <;> split <;> split <;> omega

def unit (v : Int) := v = 1 ∨ v = -1

def lift_grid (d c : Nat) (hole : Bool) (H : Nat → Nat → Int) : Prop :=
  (∀ x y, x < d → y ≤ d → retained hole c x y → retained hole c (x+1) y →
    unit (H (x+1) y - H x y)) ∧
  (∀ x y, x ≤ d → y < d → retained hole c x y → retained hole c x (y+1) →
    unit (H x (y+1) - H x y))

lemma lift_proper {d c : Nat} {hole : Bool} {H : Nat → Nat → Int}
    (h : lift_grid d c hole H) : proper d c hole (fun x y => ink (H x y)) :=
  ⟨fun x y hx hy p q => (step_ink (h.1 x y hx hy p q)).1,
   fun x y hx hy p q => (step_ink (h.2 x y hx hy p q)).1⟩

lemma horizontal_unit {off : Nat → Nat → Int} {d : Nat} (base : Nat → Int)
    (he : ∀ x ≤ d, ∀ y, x % 2 = 0 → off x y = 0)
    (ho : ∀ x ≤ d, ∀ y, x % 2 = 1 → unit (off x y)) :
    ∀ x y, x < d → unit (base y + off (x+1) y - (base y + off x y)) := by
  intro x y hx
  unfold unit at *
  by_cases h : x % 2 = 0
  · have p := he x (by omega) y h
    have q := ho (x+1) (by omega) y (by omega)
    omega
  · have p := ho x (by omega) y (by omega)
    have q := he (x+1) (by omega) y (by omega)
    omega

lemma free_lift {d c : Nat} {hole : Bool} {a b : Nat → Int} {pin : Nat → Prop}
    (hd : 4 ≤ d) (r : Nat) (hr : r+3 ≤ d) (p₁ : ¬ pin (r+1)) (p₂ : ¬ pin (r+2))
    (he : ∀ x ≤ d, x % 2 = 0 → a x = 0 ∧ b x = 0)
    (ho : ∀ x ≤ d, x % 2 = 1 → unit (a x) ∧ unit (b x)) :
    ∃ H : Nat → Nat → Int, lift_grid d c hole H ∧
      (∀ x ≤ d, H x 0 = a x ∧ H x d = (d : Int) + b x - 6) ∧
      (∀ y ≤ d, pin y → ink (H 0 y) = ink y) := by
  let s := if r = 0 then 3 else 0
  have hs : s < d := by dsimp [s]; split <;> omega
  have hs' : ¬ (r ≤ s ∧ s < r+3) := by dsimp [s]; split <;> omega
  let t := fun x => if b x - a x = 2 then r else s
  let off := fun x y => switch (a x) (b x) (t x) y
  let H := fun x y => ramp r y + off x y
  have off_even (x : Nat) (hx : x ≤ d) (y : Nat) (hp : x % 2 = 0) :
      off x y = 0 := by
    obtain ⟨ha,hb⟩ := he x hx hp
    simp [off, switch, ha, hb]
  have off_odd (x : Nat) (hx : x ≤ d) (y : Nat) (hp : x % 2 = 1) :
      unit (off x y) := by
    obtain ⟨ha,hb⟩ := ho x hx hp
    dsimp [off, switch]
    split <;> assumption
  refine ⟨H, ⟨fun x y hx _ _ _ => horizontal_unit (ramp r) off_even off_odd x y hx, ?_⟩,
    ?_, ?_⟩
  · intro x y hx hy _ _
    change unit (ramp r (y+1) + off x (y+1) - (ramp r y + off x y))
    have q := ramp_step r y
    have p := switch_step (a x) (b x) (t x) y
    change off x (y+1) - off x y = _ at p
    unfold unit
    have ss : a x = b x ∨ b x-a x = 2 ∨ b x-a x = -2 := by
      by_cases hh : x % 2 = 0
      · have e := he x hx hh
        omega
      · obtain ⟨e₁,e₂⟩ := ho x hx (by omega)
        unfold unit at e₁ e₂
        omega
    by_cases hh : y = t x
    · rw [if_pos hh] at p
      by_cases hb : b x - a x = 2
      · have e : y = r := by simpa [t, hb] using hh
        rw [if_pos (by omega)] at q
        omega
      · have e : y = s := by simpa [t, hb] using hh
        rw [if_neg (e.symm ▸ hs')] at q
        omega
    · rw [if_neg hh] at p
      split at q <;> omega
  · intro x hx
    have ht : t x < d := by dsimp [t]; split <;> omega
    have er : min 3 (d-r) = 3 := min_eq_left (by omega)
    simp only [H, off, switch, Nat.zero_le, if_pos, if_neg (Nat.not_le_of_lt ht)]
    simp [ramp, er]
    omega
  · intro y _ hp
    change ink (ramp r y + off 0 y) = _
    rw [off_even 0 (by omega) y (by decide), add_zero]
    apply ramp_color
    have h₁ : y ≠ r+1 := fun e => p₁ (e ▸ hp)
    have h₂ : y ≠ r+2 := fun e => p₂ (e ▸ hp)
    omega

def fixedOff (c : Nat) (a b : Nat → Int) (x y : Nat) :=
  switch (a x) (b x) c y

lemma locked_lift {d c : Nat} {a b : Nat → Int} (hcd : c < d)
    (he : ∀ x ≤ d, x % 2 = 0 → a x = 0 ∧ b x = 0)
    (ho : ∀ x ≤ d, x % 2 = 1 → unit (a x) ∧ unit (b x))
    (hle : ∀ x ≤ d, x ≠ c → b x ≤ a x) :
    ∃ H : Nat → Nat → Int, lift_grid d c true H ∧
      (∀ x ≤ d, H x 0 = a x ∧ H x d = (d : Int) + b x) ∧
      (∀ y ≤ d, H 0 y = y) ∧ H = (fun x (y : Nat) => (y : Int) + fixedOff c a b x y) := by
  let off := fixedOff c a b
  let H := fun x (y : Nat) => (y : Int) + off x y
  have off_even (x : Nat) (hx : x ≤ d) (y : Nat) (hp : x % 2 = 0) :
      off x y = 0 := by
    obtain ⟨ha,hb⟩ := he x hx hp
    simp [off, fixedOff, switch, ha, hb]
  have off_odd (x : Nat) (hx : x ≤ d) (y : Nat) (hp : x % 2 = 1) :
      unit (off x y) := by
    obtain ⟨ha,hb⟩ := ho x hx hp
    dsimp [off, fixedOff, switch]
    split <;> assumption
  refine ⟨H, ⟨fun x y hx _ _ _ => horizontal_unit (fun y : Nat => (y : Int))
    off_even off_odd x y hx, ?_⟩, ?_, ?_, rfl⟩
  · intro x y hx _ p _
    have q := switch_step (a x) (b x) c y
    change off x (y+1) - off x y = _ at q
    change unit (((y+1 : Nat) : Int) + off x (y+1) - ((y : Int) + off x y))
    unfold unit
    by_cases hh : y = c
    · have hn : x ≠ c := by
        rcases p with h | h | h
        · cases h
        · exact h
        · exact (h hh).elim
      have hl := hle x hx hn
      rw [if_pos hh] at q
      by_cases hp : x % 2 = 0
      · have e := he x hx hp
        omega
      · obtain ⟨e₁,e₂⟩ := ho x hx (by omega)
        unfold unit at e₁ e₂
        omega
    · rw [if_neg hh] at q
      omega
  · intro x hx
    simp [H, off, fixedOff, switch, Nat.not_le_of_lt hcd]
  · intro y hy
    simp [H, off_even 0 (by omega) y (by decide)]

noncomputable def natRim (d : Nat) (f : Nat → Nat → Fin 3) : Int :=
  walk (fun x => hor f x 0) 0 d + walk (ver f d) 0 d -
    walk (fun x => hor f x d) 0 d - walk (ver f 0) 0 d

lemma natRim_score {d : Nat} {f : Nat → Nat → Fin 3} {a b : Nat → Int}
    (ha : ∀ x ≤ d, f x 0 = ink (a x))
    (hb : ∀ x ≤ d, f x d = ink (b x))
    (sa : ∀ x < d, unit (a (x+1)-a x))
    (sb : ∀ x < d, unit (b (x+1)-b x)) :
    natRim d f = score f d a b d - score f d a b 0 := by
  have boundary (y : Nat) (h : Nat → Int)
      (hh : ∀ x ≤ d, f x y = ink (h x)) (hs : ∀ x < d, unit (h (x+1)-h x)) :
      walk (fun x => hor f x y) 0 d = h d - h 0 := by
    rw [← (by simpa only [Nat.zero_add] using walk_diff h 0 d : _ = h d - h 0)]
    apply walk_eq_of_steps
    intro i hi
    simp only [Nat.zero_add]
    unfold hor
    rw [hh i (by omega), hh (i+1) (by omega)]
    exact (step_ink (hs i hi)).2
  have h₁ := boundary 0 a ha sa
  have h₂ := boundary d b hb sb
  unfold natRim score
  rw [h₁, h₂]
  omega

lemma painted_rise {d : Nat} {H : Nat → Nat → Int} (x : Nat)
    (h : ∀ y < d, unit (H x (y+1) - H x y)) :
    walk (ver (fun x y => ink (H x y)) x) 0 d = H x d - H x 0 := by
  rw [← (by simpa only [Nat.zero_add] using walk_diff (H x) 0 d : _ = H x d - H x 0)]
  apply walk_eq_of_steps
  intro i hi
  simpa only [ver, Nat.zero_add] using (step_ink (h i hi)).2

lemma twisted {d c : Nat} {a b : Nat → Int}
    (hc : 2 ≤ c) (hcd : c+1 ≤ d)
    (hg : lift_grid d c true (fun x y => (y : Int) + fixedOff c a b x y))
    (hR : ∀ x ≤ d, c < x → a x = b x)
    (h₀ : a (c+1) = 0) (h₁ : a c = -1) (h₂ : b c = 1) :
    ∃ H : Nat → Nat → Int, proper d c true (fun x y => ink (H x y)) ∧
      (∀ x y, x ≤ c → H x y = (y : Int) + fixedOff c a b x y) ∧
      (∀ x y, x ≤ d → c < x → H x y = ramp (c-2) y + a x) ∧
      (∀ x ≤ d, H x 0 = a x ∧ ink (H x d) = ink ((d : Int) + b x)) ∧
      (∀ x ≤ d, x ≠ c → ∀ y < d, unit (H x (y+1) - H x y)) := by
  let G := fun x (y : Nat) => (y : Int) + fixedOff c a b x y
  let H := fun x y => if c < x then ramp (c-2) y + a x else G x y
  have hL (x y : Nat) (hx : x ≤ c) : H x y = G x y := by simp [H, Nat.not_lt_of_ge hx]
  have hR' (x y : Nat) (hx : c < x) : H x y = ramp (c-2) y + a x := by simp [H, hx]
  have gR (x y : Nat) (hx : x ≤ d) (hh : c < x) : G x y = (y : Int) + a x := by
    simp [G, fixedOff, switch, ← hR x hx hh]
  have vR (x y : Nat) (hx : c < x) : unit (H x (y+1) - H x y) := by
    rw [hR' _ _ hx, hR' _ _ hx, add_sub_add_right_eq_sub, ramp_step]
    unfold unit
    split <;> omega
  refine ⟨H, ⟨?_, ?_⟩, hL, fun x y _ hx => hR' x y hx, ?_, ?_⟩
  · intro x y hx hy p q
    by_cases hl : x < c
    · apply (step_ink (a := H x y) (b := H (x+1) y) ?_).1
      rw [hL _ _ (by omega), hL _ _ (by omega)]
      exact hg.1 x y hx hy p q
    by_cases hr : c < x
    · apply (step_ink (a := H x y) (b := H (x+1) y) ?_).1
      rw [hR' _ _ hr, hR' _ _ (by omega)]
      have e := hg.1 x y hx hy p q
      change unit (G (x+1) y - G x y) at e
      rw [gR _ _ (by omega) (by omega), gR _ _ (by omega) hr] at e
      unfold unit at *
      omega
    have ex : x = c := by omega
    subst x
    have hy' : y ≠ c := by
      rcases p with h | h | h
      · cases h
      · exact (h rfl).elim
      · exact h
    change ink (H c y) ≠ ink (H (c+1) y)
    rw [hL _ _ (by omega), hR' _ _ (by omega), h₀, add_zero]
    dsimp only [G, fixedOff, switch]
    rw [h₁, h₂]
    intro eq
    have ev := congrArg (fun z : Fin 3 => (z.val : Int)) eq
    simp only [ink_val, ramp] at ev
    by_cases hh : y ≤ c-2
    · rw [if_pos (by omega), min_eq_right (by omega)] at ev
      omega
    by_cases hh' : y < c
    · rw [if_pos (by omega), min_eq_right (by omega)] at ev
      omega
    rw [if_neg (by omega), min_eq_left (by omega)] at ev
    omega
  · intro x y hx hy p q
    apply (step_ink (a := H x y) (b := H x (y+1)) ?_).1
    by_cases h : c < x
    · exact vR x y h
    · rw [hL _ _ (by omega), hL _ _ (by omega)]
      exact hg.2 x y hx hy p q
  · intro x hx
    by_cases h : c < x
    · rw [hR' _ _ h, hR' _ _ h, ← hR x hx h]
      constructor
      · simp [ramp]
      · apply ink_translate
        unfold ramp
        rw [min_eq_left (by omega)]
        omega
    · rw [hL _ _ (by omega), hL _ _ (by omega)]
      simp [G, fixedOff, switch, Nat.not_le_of_lt (show c < d by omega)]
  · intro x hx hn y hy
    by_cases h : c < x
    · exact vR x y h
    · rw [hL _ _ (by omega), hL _ _ (by omega)]
      exact hg.2 x y hx hy (Or.inr (Or.inl hn)) (Or.inr (Or.inl hn))

def natPins (d : Nat) (a b : Nat → Int) (pin : Nat → Prop) (f : Nat → Nat → Fin 3) :=
  (∀ x ≤ d, f x 0 = ink (a x) ∧ f x d = ink ((d : Int) + b x)) ∧
  ∀ y ≤ d, pin y → f 0 y = ink y

def natLocks (d : Nat) (pin : Nat → Prop) := ∀ y, 0 < y → y+1 < d → pin y ∨ pin (y+1)

lemma nat_problem {d c : Nat} {a b : Nat → Int} {pin : Nat → Prop} {rel : Prop}
    (hc : 2 ≤ c) (hcd : c+1 < d) (hco : c % 2 = 1) (hde : d % 2 = 0)
    (he : ∀ x ≤ d, x % 2 = 0 → a x = 0 ∧ b x = 0)
    (ho : ∀ x ≤ d, x % 2 = 1 → unit (a x) ∧ unit (b x))
    (hR : ∀ x ≤ d, c < x → a x = b x)
    (h₁ : a c = -1) (h₂ : b c = 1)
    (hrel : rel ↔ ∀ x < c, b x ≤ a x) (hole : Bool) :
    let fit := fun hole => ∃ f, natPins d a b pin f ∧ proper d c hole f
    let lift := fun hole => ∃ H, natPins d a b pin (fun x y => ink (H x y)) ∧ lift_grid d c hole H
    (fit hole ↔ ¬ natLocks d pin ∨ (hole = true ∧ rel)) ∧
    (fit hole ↔ lift hole) ∧
    (natLocks d pin → ∀ w : Int,
      (∃ f, natPins d a b pin f ∧ proper d c true f ∧ natRim d f = 6*w) ↔
        rel ∧ (w = 0 ∨ w = -1)) := by
  dsimp only
  classical
  let top := fun x => (d : Int) + b x
  have sa : ∀ x < d, unit (a (x+1)-a x) :=
    fun x hx => by
      simpa only [zero_add] using horizontal_unit (fun _ => 0) (off := fun x _ => a x)
        (fun x hx _ hp => (he x hx hp).1) (fun x hx _ hp => (ho x hx hp).1) x 0 hx
  have sb : ∀ x < d, unit (top (x+1)-top x) :=
    fun x hx => horizontal_unit (fun _ => (d : Int)) (off := fun x _ => b x)
      (fun x hx _ hp => (he x hx hp).2) (fun x hx _ hp => (ho x hx hp).2) x 0 hx
  have hd : 4 ≤ d := by omega
  obtain ⟨az,bz⟩ := he 0 (by omega) (by decide)
  obtain ⟨ad,bd⟩ := he d (by omega) hde
  have base_zero {f : Nat → Nat → Fin 3} {h : Bool} (pf : proper d c h f)
      (pp : natPins d a b pin f) (hl : natLocks d pin) : score f d a top 0 = 0 := by
    let pin' := fun y => y = 0 ∨ y = d ∨ pin y
    apply score_zero_left (pin := pin') (by omega) pf
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · intro y hy hy'
      exact (hl y hy hy').imp (fun h => Or.inr (Or.inr h)) (fun h => Or.inr (Or.inr h))
    · intro y hy hp
      rcases hp with rfl | hp
      · simpa [az] using (pp.1 0 (by omega)).1
      rcases hp with rfl | hp
      · simpa [bz] using (pp.1 0 (by omega)).2
      exact pp.2 y hy hp
    · exact az
    · simp [top, bz]
  have necessary {f : Nat → Nat → Fin 3} {h : Bool} (pf : proper d c h f)
      (pp : natPins d a b pin f) (hl : natLocks d pin) : h = true ∧ rel := by
    have hz := base_zero pf pp hl
    have zeroes := score_zero_columns pf hz
      (fun x hx => (pp.1 x hx).1) (fun x hx => (pp.1 x hx).2) sa sb
    constructor
    · cases h
      · have z := zeroes c (by omega) (Or.inr rfl)
        have vb : |walk (ver f c) 0 d| ≤ d := (walk_bounds (r := 0) (g := ver f c)
          (fun i hi => by
            simpa only [ver, Nat.zero_add] using (step_props _ _
              (pf.2 c i (by omega) hi (Or.inl rfl) (Or.inl rfl))).1)).1
        rw [abs_le] at vb
        dsimp [score, top] at z
        omega
      · rfl
    · apply hrel.mpr
      intro x hx
      have z := zeroes x (by omega) (Or.inl hx)
      have vb := (walk_ver_bounds pf (x := x) (r := 0) (n := d)
        (by omega) (by omega) (by omega)).1
      rw [abs_le] at vb
      dsimp [score, top] at z
      omega
  have canonical (hr : rel) := locked_lift (d := d) (c := c) (by omega) he ho
    (fun x hx hn => by
      by_cases h : x < c
      · exact (hrel.mp hr) x h
      · rw [hR x hx (by omega)])
  have sufficient : (¬ natLocks d pin ∨ (hole = true ∧ rel)) →
      ∃ H, natPins d a b pin (fun x y => ink (H x y)) ∧ lift_grid d c hole H := by
    rintro (hf | ⟨rfl,hr⟩)
    · unfold natLocks at hf
      push Not at hf
      obtain ⟨i, hi, hi', p, q⟩ := hf
      let r := i-1
      have r₁ : r+1 = i := by omega
      have r₂ : r+2 = i+1 := by omega
      obtain ⟨H, hg, hp, hleft⟩ := free_lift (c := c) (hole := hole) hd r (by omega)
        (r₁.symm ▸ p) (r₂.symm ▸ q) he ho
      refine ⟨H, ⟨?_, hleft⟩, hg⟩
      intro x hx
      obtain ⟨h₀, hD⟩ := hp x hx
      change ink (H x 0) = _ ∧ ink (H x d) = _
      rw [h₀, hD]
      exact ⟨rfl, ink_translate (by omega)⟩
    · obtain ⟨H, hg, hp, hleft, _⟩ := canonical hr
      exact ⟨H, ⟨fun x hx => ⟨congrArg ink (hp x hx).1, congrArg ink (hp x hx).2⟩,
        fun y hy _ => congrArg ink (hleft y hy)⟩, hg⟩
  have fromLift : (∃ H, natPins d a b pin (fun x y => ink (H x y)) ∧ lift_grid d c hole H) →
      ∃ f, natPins d a b pin f ∧ proper d c hole f := by
    rintro ⟨H, hp, hg⟩
    exact ⟨_, hp, lift_proper hg⟩
  have fromFit : (∃ f, natPins d a b pin f ∧ proper d c hole f) →
      ¬ natLocks d pin ∨ (hole = true ∧ rel) := by
    rintro ⟨f,hp,hg⟩
    by_cases h : natLocks d pin
    · exact Or.inr (necessary hg hp h)
    · exact Or.inl h
  refine ⟨⟨fromFit, fun h => fromLift (sufficient h)⟩,
    ⟨fun h => sufficient (fromFit h), fromLift⟩, ?_⟩
  intro hl w
  constructor
  · rintro ⟨f,hp,hg,hw⟩
    refine ⟨(necessary hg hp hl).2, ?_⟩
    have ha : ∀ x ≤ d, f x 0 = ink (a x) := fun x hx => (hp.1 x hx).1
    have hb : ∀ x ≤ d, f x d = ink (top x) := fun x hx => (hp.1 x hx).2
    have hz := base_zero hg hp hl
    have left := score_zero_columns hg hz ha hb sa sb (c-1) (by omega) (Or.inl (by omega))
    have right : score f d a top d = score f d a top (c+1) := by
      apply eq_from_steps _ (by omega)
      intro x hx hx'
      apply score_step hg hx' ha hb sa sb
      intro u v hu _
      exact Or.inr (Or.inl (by omega))
    have bound := bound_around (by omega) (by omega) hg ha hb sa sb
    rw [← right, left, sub_zero, abs_le] at bound
    have rhs := (walk_ver_bounds hg (x := d) (r := 0) (n := d)
      (by omega) (by omega) (by omega)).1
    rw [abs_le] at rhs
    have signed : score f d a top d ≤ 0 := by
      unfold score
      dsimp [top]
      omega
    rw [natRim_score ha hb sa sb, hz, sub_zero] at hw
    omega
  · rintro ⟨hr, hw | hw⟩
    · subst w
      obtain ⟨H, hg, hp, hleft, _⟩ := canonical hr
      refine ⟨fun x y => ink (H x y), ⟨fun x hx =>
        ⟨congrArg ink (hp x hx).1, congrArg ink (hp x hx).2⟩,
        fun y hy _ => congrArg ink (hleft y hy)⟩, lift_proper hg, ?_⟩
      rw [natRim_score (fun x hx => congrArg ink (hp x hx).1)
        (fun x hx => congrArg ink (hp x hx).2) sa sb]
      have allSides (x : Nat) (hx : x ≤ d) (hn : x ≠ c) :
          score (fun x y => ink (H x y)) d a top x = 0 := by
        unfold score
        rw [painted_rise x (fun y hy => hg.2 x y hx hy (Or.inr (Or.inl hn)) (Or.inr (Or.inl hn))),
          (hp x hx).1, (hp x hx).2]
        simp [top]
      rw [allSides 0 (by omega) (by omega), allSides d (by omega) (by omega)]
      decide
    · subst w
      obtain ⟨G, hg, _, hleft, rfl⟩ := canonical hr
      obtain ⟨H, hproper, hL, hR', hp, hv⟩ := twisted hc (by omega) hg hR
        (he (c+1) (by omega) (by omega)).1 h₁ h₂
      refine ⟨fun x y => ink (H x y), ⟨fun x hx => ⟨congrArg ink (hp x hx).1, (hp x hx).2⟩,
        fun y hy _ => congrArg ink ((hL 0 y (by omega)).trans (hleft y hy))⟩, hproper, ?_⟩
      rw [natRim_score (fun x hx => congrArg ink (hp x hx).1) (fun x hx => (hp x hx).2) sa sb]
      unfold score
      rw [painted_rise 0 (hv 0 (by omega) (by omega)), painted_rise d (hv d (by omega) (by omega)),
        (hp 0 (by omega)).1, (hp d (by omega)).1, (hL 0 d (by omega)).trans (hleft d (by omega)),
        hR' d d (by omega) (by omega)]
      dsimp [top, ramp]
      rw [min_eq_left (by omega : 3 ≤ d-(c-2))]
      omega

def idx (d x : Nat) : Fin (d+1) := Fin.ofNat (d+1) x

@[simp] lemma idx_val {d x : Nat} (h : x ≤ d) : (idx d x).val = x := by
  change x % (d+1) = x
  exact Nat.mod_eq_of_lt (by omega)

@[simp] lemma idx_fin {d : Nat} (x : Fin (d+1)) : idx d x.val = x :=
  Fin.ext (idx_val (by omega))

@[simp] lemma idx_zero (d : Nat) : idx d 0 = 0 := rfl

@[simp] lemma idx_last (d : Nat) : idx d d = Fin.last d :=
  Fin.ext (idx_val (by omega))

def asNat {d : Nat} {α : Type*} (f : Fin (d+1) × Fin (d+1) → α) (x y : Nat) :=
  f (idx d x, idx d y)

def asFin {d : Nat} {α : Type*} (f : Nat → Nat → α) (p : Fin (d+1) × Fin (d+1)) :=
  f p.1.val p.2.val

def finProper {d : Nat} {α : Type*} (c : Nat) (hole : Bool) (rel : α → α → Prop)
    (f : Fin (d+1) × Fin (d+1) → α) :=
  ∀ p q, retained hole c p.1.val p.2.val ∧ retained hole c q.1.val q.2.val ∧
    ((p.1 = q.1 ∧ (p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val))) → rel (f p) (f q)

def natProper {α : Type*} (d c : Nat) (hole : Bool) (rel : α → α → Prop) (f : Nat → Nat → α) :=
  (∀ x y, x < d → y ≤ d → retained hole c x y → retained hole c (x+1) y →
    rel (f x y) (f (x+1) y)) ∧
  (∀ x y, x ≤ d → y < d → retained hole c x y → retained hole c x (y+1) →
    rel (f x y) (f x (y+1)))

lemma proper_asNat {d c : Nat} {hole : Bool} {α : Type*} {rel : α → α → Prop}
    {f : Fin (d+1) × Fin (d+1) → α} (h : finProper c hole rel f) :
    natProper d c hole rel (asNat f) := by
  constructor
  · intro x y hx hy p q
    apply h (idx d x, idx d y) (idx d (x+1), idx d y)
    exact ⟨by simpa [idx_val (show x ≤ d by omega), idx_val hy] using p,
      by simpa [idx_val (show x+1 ≤ d by omega), idx_val hy] using q,
      Or.inr ⟨rfl, Or.inl (by simp [idx_val (show x ≤ d by omega), idx_val (show x+1 ≤ d by omega)])⟩⟩
  · intro x y hx hy p q
    apply h (idx d x, idx d y) (idx d x, idx d (y+1))
    exact ⟨by simpa [idx_val hx, idx_val (show y ≤ d by omega)] using p,
      by simpa [idx_val hx, idx_val (show y+1 ≤ d by omega)] using q,
      Or.inl ⟨rfl, Or.inl (by simp [idx_val (show y ≤ d by omega), idx_val (show y+1 ≤ d by omega)])⟩⟩

lemma proper_asFin {d c : Nat} {hole : Bool} {α : Type*} {rel : α → α → Prop}
    {f : Nat → Nat → α} (symm : ∀ {a b}, rel a b → rel b a)
    (h : natProper d c hole rel f) : finProper (d := d) c hole rel (asFin f) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ ⟨p,q,he⟩
  have hx := x.isLt
  have hy := y.isLt
  have hu := u.isLt
  have hv := v.isLt
  dsimp only [asFin] at *
  rcases he with ⟨e, ev | ev⟩ | ⟨e, ex | ex⟩
  · change x = u at e
    subst u
    change y.val+1 = v.val at ev
    rw [← ev] at q ⊢
    exact h.2 _ _ (by omega) (by omega) p q
  · change x = u at e
    subst u
    change v.val+1 = y.val at ev
    rw [← ev] at p ⊢
    exact symm (h.2 _ _ (by omega) (by omega) q p)
  · change y = v at e
    subst v
    change x.val+1 = u.val at ex
    rw [← ex] at q ⊢
    exact h.1 _ _ (by omega) (by omega) p q
  · change y = v at e
    subst v
    change u.val+1 = x.val at ex
    rw [← ex] at p ⊢
    exact symm (h.1 _ _ (by omega) (by omega) q p)

lemma unit_abs (u v : Int) : unit (v-u) ↔ |u-v| = 1 := by
  unfold unit
  rw [abs_eq (by decide : (0 : Int) ≤ 1)]
  omega

lemma lift_asNat {d c : Nat} {hole : Bool} {H : Fin (d+1) × Fin (d+1) → Int}
    (h : finProper c hole (fun u v => |u-v| = 1) H) :
    lift_grid d c hole (asNat H) := by
  have p := proper_asNat h
  exact ⟨fun x y hx hy a b => (unit_abs _ _).mpr (p.1 x y hx hy a b),
    fun x y hx hy a b => (unit_abs _ _).mpr (p.2 x y hx hy a b)⟩

lemma lift_asFin {d c : Nat} {hole : Bool} {H : Nat → Nat → Int}
    (h : lift_grid d c hole H) : finProper (d := d) c hole (fun u v => |u-v| = 1) (asFin H) := by
  apply proper_asFin (rel := fun u v : Int => |u-v| = 1)
  · intro u v hu
    simpa only [abs_sub_comm v u] using hu
  · exact ⟨fun x y hx hy a b => (unit_abs _ _).mp (h.1 x y hx hy a b),
    fun x y hx hy a b => (unit_abs _ _).mp (h.2 x y hx hy a b)⟩

def finPins {d : Nat} (a b : Nat → Int) (S : Finset (Fin (d+1)))
    (f : Fin (d+1) × Fin (d+1) → Fin 3) :=
  (∀ x, f (x,0) = ink (a x.val) ∧ f (x,Fin.last d) = ink ((d : Int) + b x.val)) ∧
  ∀ y ∈ S, f (0,y) = ink (y.val : Int)

lemma pins_asNat {d : Nat} {a b : Nat → Int} {S : Finset (Fin (d+1))}
    {f : Fin (d+1) × Fin (d+1) → Fin 3} (h : finPins a b S f) :
    natPins d a b (fun y => idx d y ∈ S) (asNat f) := by
  exact ⟨fun x hx => by simpa only [asNat, idx_val hx, idx_zero, idx_last] using h.1 (idx d x),
    fun y hy hp => by simpa only [asNat, idx_val hy, idx_zero] using h.2 (idx d y) hp⟩

lemma pins_asFin {d : Nat} {a b : Nat → Int} {S : Finset (Fin (d+1))}
    {f : Nat → Nat → Fin 3} (h : natPins d a b (fun y => idx d y ∈ S) f) :
    finPins a b S (asFin f) := by
  exact ⟨fun x => h.1 x.val (by have := x.isLt; omega),
    fun y hy => h.2 y.val (by have := y.isLt; omega) (by simpa only [idx_fin] using hy)⟩

def finLocks {d : Nat} (S : Finset (Fin (d+1))) :=
  ∀ i j : Fin (d+1), 0 < i.val → j.val = i.val+1 → j.val < d → i ∈ S ∨ j ∈ S

lemma locks_iff {d : Nat} (S : Finset (Fin (d+1))) :
    finLocks S ↔ natLocks d (fun y => idx d y ∈ S) := by
  constructor
  · intro h y hy hy'
    exact h (idx d y) (idx d (y+1)) (by rwa [idx_val (by omega)])
      (by rw [idx_val (by omega), idx_val (by omega)]) (by rwa [idx_val (by omega)])
  · intro h i j hi hj hj'
    have q := h i.val hi (by omega)
    simpa only [← hj, idx_fin] using q

noncomputable def finRim {d : Nat} (f : Fin (d+1) × Fin (d+1) → Fin 3) :=
  ∑ i : Fin d,
    (step (f (i.castSucc,0)) (f (i.succ,0)) +
     step (f (Fin.last d,i.castSucc)) (f (Fin.last d,i.succ)) -
     step (f (i.castSucc,Fin.last d)) (f (i.succ,Fin.last d)) -
     step (f (0,i.castSucc)) (f (0,i.succ)))

lemma rim_asNat {d : Nat} (f : Fin (d+1) × Fin (d+1) → Fin 3) :
    natRim d (asNat f) = finRim f := by
  simp only [natRim, walk_sum, finRim, Finset.sum_sub_distrib, Finset.sum_add_distrib, hor, ver]
  have h (i : Fin d) : idx d i.val = i.castSucc := idx_fin i.castSucc
  have h' (i : Fin d) : idx d (i.val+1) = i.succ := idx_fin i.succ
  simp only [asNat, h, h', idx_zero, idx_last]

lemma rim_asFin {d : Nat} (f : Nat → Nat → Fin 3) :
    finRim (d := d) (asFin f) = natRim d f := by
  simp only [natRim, walk_sum, finRim, Finset.sum_sub_distrib, Finset.sum_add_distrib, hor, ver]
  congr 1 <;> congr 1 <;> congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> rfl

noncomputable def bump (k : Nat) (upper : Bool) (A : Finset (Fin k)) (x : Nat) : Int :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  if x % 2 = 0 then 0
  else if x < 2*k+1 then (if ∃ i ∈ A, x = 2*i.val+1 then 1 else -1)
  else if x = 2*k+1 then (if upper then 1 else -1) else 1

lemma bump_inclusion (k : Nat) (A B : Finset (Fin k)) :
    B ⊆ A ↔ ∀ x < 2*k+1, bump k true B x ≤ bump k false A x := by
  classical
  constructor
  · intro h x hx
    unfold bump
    rw [if_pos hx]
    split
    · exact le_refl _
    · split
      · rename_i hm
        obtain ⟨i, hi, e⟩ := hm
        rw [if_pos (show ∃ i ∈ A, x = 2*i.val+1 from ⟨i,h hi,e⟩)]
      · split <;> omega
  · intro h i hi
    have hi' := i.isLt
    have hx : 2*i.val+1 < 2*k+1 := by omega
    have ho : ¬ ((2*i.val+1) % 2 = 0) := by omega
    specialize h (2*i.val+1) hx
    unfold bump at h
    rw [if_neg ho, if_pos hx, if_neg ho, if_pos hx,
      if_pos (show ∃ j ∈ B, 2*i.val+1 = 2*j.val+1 from ⟨i,hi,rfl⟩)] at h
    split at h
    · rename_i hm
      obtain ⟨j,hj,e⟩ := hm
      have eq : i = j := Fin.ext (by omega)
      simpa only [eq] using hj
    · omega

lemma fit_iff_nat {d c : Nat} {hole : Bool} {a b : Nat → Int} {S : Finset (Fin (d+1))} :
    (∃ f, finPins a b S f ∧ finProper c hole (· ≠ ·) f) ↔
    (∃ f, natPins d a b (fun y => idx d y ∈ S) f ∧ proper d c hole f) := by
  constructor
  · rintro ⟨f, hp, hf⟩
    exact ⟨asNat f, pins_asNat hp, proper_asNat hf⟩
  · rintro ⟨f, hp, hf⟩
    exact ⟨asFin f, pins_asFin hp, proper_asFin (rel := (· ≠ ·)) (fun h => Ne.symm h) hf⟩

lemma lift_iff_nat {d c : Nat} {hole : Bool} {a b : Nat → Int} {S : Finset (Fin (d+1))} :
    (∃ H, finPins a b S (fun p => ink (H p)) ∧ finProper c hole (fun u v => |u-v| = 1) H) ↔
    (∃ H, natPins d a b (fun y => idx d y ∈ S) (fun x y => ink (H x y)) ∧ lift_grid d c hole H) := by
  constructor
  · rintro ⟨H, hp, hf⟩
    exact ⟨asNat H, pins_asNat hp, lift_asNat hf⟩
  · rintro ⟨H, hp, hf⟩
    exact ⟨asFin H, pins_asFin hp, lift_asFin hf⟩

lemma wind_iff_nat {d c : Nat} {a b : Nat → Int} {S : Finset (Fin (d+1))} (w : Int) :
    (∃ f, finPins a b S f ∧ finProper c true (· ≠ ·) f ∧ finRim f = 6*w) ↔
    (∃ f, natPins d a b (fun y => idx d y ∈ S) f ∧ proper d c true f ∧ natRim d f = 6*w) := by
  constructor
  · rintro ⟨f, hp, hf, hw⟩
    exact ⟨asNat f, pins_asNat hp, proper_asNat hf, (rim_asNat f).trans hw⟩
  · rintro ⟨f, hp, hf, hw⟩
    exact ⟨asFin f, pins_asFin hp, proper_asFin (rel := (· ≠ ·)) (fun h => Ne.symm h) hf, (rim_asFin f).trans hw⟩

lemma main (k : Nat) (hk : 1 ≤ k) :
    let d := 4*k+2
    let c := 2*k+1
    ∀ (A B : Finset (Fin k)) (S : Finset (Fin (d+1))) (hole : Bool),
    let a := bump k false A
    let b := bump k true B
    ((∃ f, finPins a b S f ∧ finProper c hole (· ≠ ·) f) ↔
      ¬ finLocks S ∨ (hole = true ∧ B ⊆ A)) ∧
    ((∃ f, finPins a b S f ∧ finProper c hole (· ≠ ·) f) ↔
      ∃ H, finPins a b S (fun p => ink (H p)) ∧ finProper c hole (fun u v => |u-v| = 1) H) ∧
    (finLocks S → ∀ w : Int,
      (∃ f, finPins a b S f ∧ finProper c true (· ≠ ·) f ∧ finRim f = 6*w) ↔
        B ⊆ A ∧ (w = 0 ∨ w = -1)) := by
  dsimp only
  intro A B S hole
  rw [fit_iff_nat, lift_iff_nat, locks_iff]
  simp_rw [wind_iff_nat]
  apply nat_problem (by omega) (by omega) (by omega) (by omega) _ _ _ _ _
    (bump_inclusion k A B) hole
  · intro x _ h
    simp [bump, h]
  · intro x _ h
    have hn : x % 2 ≠ 0 := by omega
    constructor <;> simp only [bump, if_neg hn] <;>
      split <;> split <;> first | exact Or.inl rfl | exact Or.inr rfl | split <;>
        first | exact Or.inl rfl | exact Or.inr rfl
  · intro x _ h
    have h₀ : ¬ x < 2*k+1 := by omega
    have h₁ : x ≠ 2*k+1 := by omega
    simp [bump, h₀, h₁]
  · have h : (2*k+1) % 2 ≠ 0 := by omega
    simp [bump, h]
  · have h : (2*k+1) % 2 ≠ 0 := by omega
    simp [bump, h]

end PEqualNP.Outside.L_lib_2254

theorem PEqualNP.Outside.L_lib_2254 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat, 1 ≤ k →
  let D := 4*k+2
  let c := 2*k+1
  let J := Fin (D+1)
  let W := J → Fin 3
  let V := J × J
  let ink := fun (t : Int) => Fin.ofNat 3 (t % 3).toNat
  let adj := fun (p q : V) =>
    (p.1 = q.1 ∧ (p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val))
  let keep := fun (hole : Bool) (p : V) => hole = false ∨ p.1.val ≠ c ∨ p.2.val ≠ c
  let edges := fun (hole : Bool) (p q : V) => keep hole p ∧ keep hole q ∧ adj p q
  let pins := fun (S : Finset J) (a b : W) (f : V → Fin 3) =>
    (∀ x : J, f (x,0) = a x ∧ f (x,Fin.last D) = b x) ∧
    ∀ y ∈ S, f (0,y) = ink (y.val : Int)
  let fits := fun (hole : Bool) (S : Finset J) (a b : W) =>
    ∃ f : V → Fin 3, pins S a b f ∧ ∀ p q : V, edges hole p q → f p ≠ f q
  let lifted := fun (hole : Bool) (S : Finset J) (a b : W) =>
    ∃ H : V → Int, pins S a b (fun p => ink (H p)) ∧
      ∀ p q : V, edges hole p q → |H p - H q| = 1
  let locks := fun (S : Finset J) =>
    ∀ i j : J, 0 < i.val → j.val = i.val+1 → j.val < D → i ∈ S ∨ j ∈ S
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let rim := fun (f : V → Fin 3) => ∑ i : Fin D,
    (step (f (i.castSucc,0)) (f (i.succ,0)) +
     step (f (Fin.last D,i.castSucc)) (f (Fin.last D,i.succ)) -
     step (f (i.castSucc,Fin.last D)) (f (i.succ,Fin.last D)) -
     step (f (0,i.castSucc)) (f (0,i.succ)))
  let height := fun (upper : Bool) (A : Finset (Fin k)) (x : J) =>
    if x.val % 2 = 0 then (0 : Int)
    else if x.val < c then
      (if ∃ i ∈ A, x.val = 2*i.val+1 then (1 : Int) else -1)
    else if x.val = c then (if upper then (1 : Int) else -1) else 1
  ∀ (A B : Finset (Fin k)) (S : Finset J) (hole : Bool),
    let a := fun x => ink (height false A x)
    let b := fun x => ink ((D : Int) + height true B x)
    (fits hole S a b ↔ ¬ locks S ∨ (hole = true ∧ B ⊆ A)) ∧
      (fits hole S a b ↔ lifted hole S a b) ∧
    (locks S → ∀ w : Int,
      (∃ f : V → Fin 3, pins S a b f ∧ (∀ p q : V, edges true p q → f p ≠ f q) ∧
        rim f = 6*w) ↔ B ⊆ A ∧ (w = 0 ∨ w = -1)) := by
  exact PEqualNP.Outside.L_lib_2254.main
