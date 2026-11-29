import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2747

def col3 (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩

theorem col3_val (k : ℕ) : (col3 k).val = k % 3 := rfl

theorem col3_eq_iff (k l : ℕ) : col3 k = col3 l ↔ k % 3 = l % 3 := by
  constructor
  · intro h
    have := congrArg Fin.val h
    simpa only [col3_val] using this
  · intro h
    apply Fin.ext
    simpa only [col3_val] using h

def inV (b x y : ℕ) : Prop := x ≤ 3*b+6 ∧ y ≤ 3*b+6 ∧
  ((x ≤ b ∨ (b+3 ≤ x ∧ x ≤ 2*b+3) ∨ 2*b+6 ≤ x) ∨ (y ≤ b ∨ (b+3 ≤ y ∧ y ≤ 2*b+3) ∨ 2*b+6 ≤ y))

def inJ (b x y : ℕ) : Prop := b+3 ≤ x ∧ x ≤ 2*b+3 ∧ b+3 ≤ y ∧ y ≤ 2*b+3

theorem inJ_inV {b x y : ℕ} (h : inJ b x y) : inV b x y := by
  unfold inJ at h; unfold inV; omega

def acv (b x y : ℕ) : ℕ :=
  if b+1 ≤ x ∧ x ≤ b+2 ∧ b+3 ≤ y ∧ y ≤ 2*b+3 then y + 2*x + 2*b
  else if b+1 ≤ y ∧ y ≤ b+2 ∧ b+3 ≤ x ∧ x ≤ 2*b+3 then x + 2*y + 2*b
  else x + y

def ac (b x y : ℕ) : Fin 3 := col3 (acv b x y)

def cv (b : ℕ) (D : Finset (ℕ × ℕ)) (x y : ℕ) : ℕ := if (x,y) ∈ D then x+y+2 else acv b x y

def colD (b : ℕ) (D : Finset (ℕ × ℕ)) (x y : ℕ) : Fin 3 := col3 (cv b D x y)

def Jf (b : ℕ) : Finset (ℕ × ℕ) := Finset.Icc (b+3) (2*b+3) ×ˢ Finset.Icc (b+3) (2*b+3)

def fc (b : ℕ) : ℕ → ℕ → Fin 3 := colD b (Jf b)

theorem mem_Jf (b : ℕ) (c : ℕ × ℕ) : c ∈ Jf b ↔ inJ b c.1 c.2 := by
  unfold Jf inJ
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

def properP (b : ℕ) (f : ℕ → ℕ → Fin 3) : Prop := ∀ x y, inV b x y →
  (inV b (x+1) y → f x y ≠ f (x+1) y) ∧ (inV b x (y+1) → f x y ≠ f x (y+1))

def fitsP (b : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  properP b f ∧ ∀ x y, inV b x y → ¬ inJ b x y → f x y = ac b x y

def IsDown (b : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ c ∈ D, inJ b c.1 c.2 ∧ ∀ x y, inJ b x y → x ≤ c.1 → y ≤ c.2 → (x,y) ∈ D

theorem acv_J {b x y : ℕ} (h : inJ b x y) : acv b x y = x + y := by
  unfold inJ at h; unfold acv; split_ifs <;> omega

theorem ac_J {b x y : ℕ} (h : inJ b x y) : ac b x y = col3 (x+y) := by
  unfold ac; rw [acv_J h]

theorem colD_in {b : ℕ} {D : Finset (ℕ × ℕ)} {x y : ℕ} (h : (x,y) ∈ D) :
    colD b D x y = col3 (x+y+2) := by
  unfold colD cv; rw [if_pos h]

theorem colD_out {b : ℕ} {D : Finset (ℕ × ℕ)} {x y : ℕ} (h : (x,y) ∉ D) :
    colD b D x y = ac b x y := by
  unfold colD cv ac; rw [if_neg h]

theorem col3_ne2 (k : ℕ) : col3 (k+2) ≠ col3 k := by
  rw [Ne, col3_eq_iff]; omega

theorem fc_J {b x y : ℕ} (h : inJ b x y) : fc b x y = col3 (x+y+2) :=
  colD_in ((mem_Jf b (x,y)).2 h)

theorem isDown_Jf (b : ℕ) : IsDown b (Jf b) := by
  intro c hc
  exact ⟨(mem_Jf b c).1 hc, fun x y h _ _ => (mem_Jf b (x,y)).2 h⟩

theorem proper_colD (b : ℕ) (D : Finset (ℕ × ℕ)) (hD : IsDown b D) : properP b (colD b D) := by
  intro x y hv
  constructor
  · intro hv'
    unfold colD
    rw [Ne, col3_eq_iff]
    unfold cv
    by_cases h1 : (x,y) ∈ D <;> by_cases h2 : (x+1,y) ∈ D
    · rw [if_pos h1, if_pos h2]; omega
    · rw [if_pos h1, if_neg h2]
      have hj := (hD _ h1).1
      unfold inJ at hj; unfold acv inV at *
      dsimp only at hj
      split_ifs <;> omega
    · rw [if_neg h1, if_pos h2]
      have hj := (hD _ h2).1
      have hnj : ¬ inJ b x y := fun hj' => h1 ((hD _ h2).2 x y hj' (Nat.le_succ x) (le_refl _))
      unfold inJ at hj hnj; unfold acv inV at *
      dsimp only at hj
      split_ifs <;> omega
    · rw [if_neg h1, if_neg h2]
      unfold acv inV at *
      split_ifs <;> omega
  · intro hv'
    unfold colD
    rw [Ne, col3_eq_iff]
    unfold cv
    by_cases h1 : (x,y) ∈ D <;> by_cases h2 : (x,y+1) ∈ D
    · rw [if_pos h1, if_pos h2]; omega
    · rw [if_pos h1, if_neg h2]
      have hj := (hD _ h1).1
      unfold inJ at hj; unfold acv inV at *
      dsimp only at hj
      split_ifs <;> omega
    · rw [if_neg h1, if_pos h2]
      have hj := (hD _ h2).1
      have hnj : ¬ inJ b x y := fun hj' => h1 ((hD _ h2).2 x y hj' (le_refl _) (Nat.le_succ y))
      unfold inJ at hj hnj; unfold acv inV at *
      dsimp only at hj
      split_ifs <;> omega
    · rw [if_neg h1, if_neg h2]
      unfold acv inV at *
      split_ifs <;> omega

theorem fits_colD (b : ℕ) (D : Finset (ℕ × ℕ)) (hD : IsDown b D) : fitsP b (colD b D) := by
  refine ⟨proper_colD b D hD, ?_⟩
  intro x y _ hnj
  exact colD_out (fun h => hnj (hD _ h).1)

theorem colD_empty (b : ℕ) : colD b ∅ = ac b := by
  funext x y
  exact colD_out (by simp)

theorem isDown_empty (b : ℕ) : IsDown b ∅ := by
  intro c hc; simp at hc

theorem band_iff (b x : ℕ) (hx : x ≤ 2*(b+3)+b) :
    x % (b+3) ≤ b ↔ (x ≤ b ∨ (b+3 ≤ x ∧ x ≤ 2*b+3) ∨ 2*b+6 ≤ x) := by
  rcases lt_or_ge x (b+3) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rcases lt_or_ge x (2*(b+3)) with h2 | h2
    · have e : x % (b+3) = x - (b+3) := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      rw [e]; omega
    · have e : x % (b+3) = x - (b+3) - (b+3) := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [e]; omega

noncomputable def Vs (b : ℕ) : Finset (ℕ × ℕ) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.range (2*(b+3)+b+1)) ×ˢ (Finset.range (2*(b+3)+b+1))).filter
    (fun v => v.1 % (b+3) ≤ b ∨ v.2 % (b+3) ≤ b)

noncomputable def Js (b : ℕ) : Finset (ℕ × ℕ) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Vs b).filter (fun v => v.1 % (b+3) ≤ b ∧ v.2 % (b+3) ≤ b ∧
    ¬ (v.1 ≤ b ∨ 2*(b+3) ≤ v.1) ∧ ¬ (v.2 ≤ b ∨ 2*(b+3) ≤ v.2))

theorem mem_Vs (b : ℕ) (v : ℕ × ℕ) : v ∈ Vs b ↔ inV b v.1 v.2 := by
  unfold Vs inV
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [band_iff b _ (by omega), band_iff b _ (by omega)] at h3
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [band_iff b _ (by omega), band_iff b _ (by omega)]
    exact h3

theorem mem_Js (b : ℕ) (v : ℕ × ℕ) : v ∈ Js b ↔ inJ b v.1 v.2 := by
  unfold Js
  simp only [Finset.mem_filter, mem_Vs]
  unfold inV inJ
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
    rw [band_iff b _ (by omega)] at h4 h5
    omega
  · intro h
    refine ⟨by omega, ?_, ?_, by omega, by omega⟩
    · rw [band_iff b _ (by omega)]; omega
    · rw [band_iff b _ (by omega)]; omega

theorem mem_sdiff_g {α : Type} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ s \ t ↔ a ∈ s ∧ a ∉ t := Finset.mem_sdiff

noncomputable def properS (b : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  ∀ v ∈ Vs b,
    ((v.1+1,v.2) ∈ Vs b → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ Vs b → f v.1 v.2 ≠ f v.1 (v.2+1))

def agreeS (U : Finset (ℕ × ℕ)) (f g : ℕ → ℕ → Fin 3) : Prop := ∀ v ∈ U, f v.1 v.2 = g v.1 v.2

noncomputable def fitsS (b : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  properS b f ∧ agreeS (Vs b \ Js b) f (ac b)

theorem properS_iff (b : ℕ) (f : ℕ → ℕ → Fin 3) : properS b f ↔ properP b f := by
  unfold properS properP
  constructor
  · intro h x y hv
    have := h (x,y) ((mem_Vs b _).2 hv)
    simp only [mem_Vs] at this
    exact this
  · intro h v hv
    have := h v.1 v.2 ((mem_Vs b _).1 hv)
    simp only [mem_Vs]
    exact this

theorem fitsS_iff (b : ℕ) (f : ℕ → ℕ → Fin 3) : fitsS b f ↔ fitsP b f := by
  unfold fitsS fitsP agreeS
  rw [properS_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x y hv hj => h2 (x,y) ?_⟩
    rw [mem_sdiff_g, mem_Vs, mem_Js]
    exact ⟨hv, hj⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v hv => ?_⟩
    rw [mem_sdiff_g, mem_Vs, mem_Js] at hv
    exact h2 v.1 v.2 hv.1 hv.2

theorem agreeV_iff (b : ℕ) (f g : ℕ → ℕ → Fin 3) :
    agreeS (Vs b) f g ↔ ∀ x y, inV b x y → f x y = g x y := by
  unfold agreeS
  constructor
  · intro h x y hv
    exact h (x,y) ((mem_Vs b _).2 hv)
  · intro h v hv
    exact h v.1 v.2 ((mem_Vs b _).1 hv)

theorem T_proper (b : ℕ) : properS b (ac b) := by
  rw [properS_iff, ← colD_empty]
  exact proper_colD b ∅ (isDown_empty b)

theorem T_affine (b : ℕ) : ∀ v ∈ Vs b,
    (v.1 ≤ b ∨ 2*(b+3) ≤ v.1) ∨ (v.2 ≤ b ∨ 2*(b+3) ≤ v.2) ∨
      (v.1 % (b+3) ≤ b ∧ v.2 % (b+3) ≤ b) →
      (ac b v.1 v.2).val = (v.1+v.2) % 3 := by
  intro v hv h
  rw [mem_Vs] at hv
  unfold inV at hv
  have h' : (v.1 ≤ b ∨ 2*(b+3) ≤ v.1) ∨ (v.2 ≤ b ∨ 2*(b+3) ≤ v.2) ∨
      ((v.1 ≤ b ∨ (b+3 ≤ v.1 ∧ v.1 ≤ 2*b+3) ∨ 2*b+6 ≤ v.1) ∧
       (v.2 ≤ b ∨ (b+3 ≤ v.2 ∧ v.2 ≤ 2*b+3) ∨ 2*b+6 ≤ v.2)) := by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [band_iff b _ (by omega), band_iff b _ (by omega)] at h
      exact Or.inr (Or.inr h)
  unfold ac
  rw [col3_val]
  unfold acv
  split_ifs <;> omega

theorem T_full (b : ℕ) : fitsS b (fc b) := by
  rw [fitsS_iff]
  exact fits_colD b _ (isDown_Jf b)

theorem T_ne (b : ℕ) : ∀ v ∈ Js b, ac b v.1 v.2 ≠ fc b v.1 v.2 := by
  intro v hv
  rw [mem_Js] at hv
  rw [ac_J hv, fc_J hv]
  exact (col3_ne2 _).symm

theorem fits_struct (b : ℕ) (f : ℕ → ℕ → Fin 3) (hf : fitsP b f) :
    ∃ D : Finset (ℕ × ℕ), IsDown b D ∧ ∀ x y, inV b x y → f x y = colD b D x y := by
  have nv : ∀ {u w : Fin 3}, u ≠ w → u.val ≠ w.val := fun h h' => h (Fin.ext h')
  have lt3 : ∀ x y, (f x y).val < 3 := fun x y => (f x y).isLt
  have hH : ∀ x y, inJ b x y → inJ b (x+1) y → (f x y).val ≠ (f (x+1) y).val := by
    intro x y h1 h2
    exact nv ((hf.1 x y (inJ_inV h1)).1 (inJ_inV h2))
  have hU : ∀ x y, inJ b x y → inJ b x (y+1) → (f x y).val ≠ (f x (y+1)).val := by
    intro x y h1 h2
    exact nv ((hf.1 x y (inJ_inV h1)).2 (inJ_inV h2))
  have hbot : ∀ x, b+3 ≤ x → x ≤ 2*b+3 → (f x (b+3)).val ≠ (x + (b+3) + 1) % 3 := by
    intro x h1 h2
    have hv : inV b x (b+2) := by unfold inV; omega
    have hv' : inV b x (b+2+1) := by unfold inV; omega
    have hnj : ¬ inJ b x (b+2) := by unfold inJ; omega
    have e1 := nv ((hf.1 x (b+2) hv).2 hv')
    rw [hf.2 x (b+2) hv hnj] at e1
    have e2 : (ac b x (b+2)).val = (x + 4*b + 4) % 3 := by
      unfold ac; rw [col3_val]; unfold acv; split_ifs <;> omega
    rw [e2] at e1
    have e3 : f x (b+2+1) = f x (b+3) := rfl
    rw [e3] at e1
    omega
  have hright : ∀ y, b+3 ≤ y → y ≤ 2*b+3 → (f (2*b+3) y).val ≠ (2*b+3 + y + 1) % 3 := by
    intro y h1 h2
    have hv : inV b (2*b+3) y := by unfold inV; omega
    have hv' : inV b (2*b+3+1) y := by unfold inV; omega
    have hnj : ¬ inJ b (2*b+3+1) y := by unfold inJ; omega
    have e1 := nv ((hf.1 (2*b+3) y hv).1 hv')
    rw [hf.2 (2*b+3+1) y hv' hnj] at e1
    have e2 : (ac b (2*b+3+1) y).val = (2*b + 4 + y) % 3 := by
      unfold ac; rw [col3_val]; unfold acv; split_ifs <;> omega
    rw [e2] at e1
    omega
  have claimA : ∀ j, j ≤ b → ∀ x, b+3 ≤ x → x ≤ 2*b+3 →
      (f x (b+3+j)).val ≠ (x + (b+3+j) + 1) % 3 := by
    intro j
    induction j with
    | zero => intro _ x h1 h2; exact hbot x h1 h2
    | succ j ih =>
      intro hj x h1 h2 hbad
      have ih' := ih (by omega)
      have prop : ∀ m, x + m ≤ 2*b+3 →
          (f (x+m) (b+3+(j+1))).val = (x + m + (b+3+(j+1)) + 1) % 3 := by
        intro m
        induction m with
        | zero => intro _; exact hbad
        | succ m ihm =>
          intro hm
          have e0 := ihm (by omega)
          have j1 : inJ b (x+m) (b+3+j) := by unfold inJ; omega
          have j2 : inJ b (x+m) (b+3+j+1) := by unfold inJ; omega
          have j3 : inJ b (x+m+1) (b+3+j) := by unfold inJ; omega
          have j4 : inJ b (x+m+1) (b+3+j+1) := by unfold inJ; omega
          have a1 := hU _ _ j1 j2
          have a2 := ih' (x+m) (by omega) (by omega)
          have a3 := hH _ _ j1 j3
          have a4 := ih' (x+m+1) (by omega) (by omega)
          have a5 := hU _ _ j3 j4
          have a6 := hH _ _ j2 j4
          have l1 := lt3 (x+m) (b+3+j)
          have l2 := lt3 (x+m) (b+3+j+1)
          have l3 := lt3 (x+m+1) (b+3+j)
          have l4 := lt3 (x+m+1) (b+3+j+1)
          have r1 : f (x+m) (b+3+(j+1)) = f (x+m) (b+3+j+1) := rfl
          have r2 : f (x+(m+1)) (b+3+(j+1)) = f (x+m+1) (b+3+j+1) := rfl
          rw [r1] at e0
          rw [r2]
          omega
      have := prop (2*b+3 - x) (by omega)
      have e : x + (2*b+3-x) = 2*b+3 := by omega
      rw [e] at this
      exact hright (b+3+(j+1)) (by omega) (by omega) this
  have claimA' : ∀ x y, inJ b x y → (f x y).val ≠ (x + y + 1) % 3 := by
    intro x y h
    unfold inJ at h
    have := claimA (y - (b+3)) (by omega) x (by omega) (by omega)
    have e : b+3+(y-(b+3)) = y := by omega
    rw [e] at this
    exact this
  refine ⟨(Jf b).filter (fun c => (f c.1 c.2).val = (c.1 + c.2 + 2) % 3), ?_, ?_⟩
  · have stepL : ∀ x y, inJ b x y → (f (x+1) y).val = (x+1+y+2) % 3 → inJ b (x+1) y →
        (f x y).val = (x+y+2) % 3 := by
      intro x y h1 h2 h3
      have := hH x y h1 h3
      have := claimA' x y h1
      have := lt3 x y
      omega
    have stepD : ∀ x y, inJ b x y → (f x (y+1)).val = (x+(y+1)+2) % 3 → inJ b x (y+1) →
        (f x y).val = (x+y+2) % 3 := by
      intro x y h1 h2 h3
      have := hU x y h1 h3
      have := claimA' x y h1
      have := lt3 x y
      omega
    have goL : ∀ m x y, inJ b x y → inJ b (x+m) y → (f (x+m) y).val = (x+m+y+2) % 3 →
        (f x y).val = (x+y+2) % 3 := by
      intro m
      induction m with
      | zero => intro x y _ _ h; exact h
      | succ m ih =>
        intro x y h1 h2 h3
        have hm : inJ b (x+m) y := by unfold inJ at *; omega
        exact ih x y h1 hm (stepL (x+m) y hm h3 h2)
    have goD : ∀ m x y, inJ b x y → inJ b x (y+m) → (f x (y+m)).val = (x+(y+m)+2) % 3 →
        (f x y).val = (x+y+2) % 3 := by
      intro m
      induction m with
      | zero => intro x y _ _ h; exact h
      | succ m ih =>
        intro x y h1 h2 h3
        have hm : inJ b x (y+m) := by unfold inJ at *; omega
        exact ih x y h1 hm (stepD x (y+m) hm h3 h2)
    intro c hc
    rw [Finset.mem_filter, mem_Jf] at hc
    refine ⟨hc.1, fun x y hxy hx hy => ?_⟩
    rw [Finset.mem_filter, mem_Jf]
    refine ⟨hxy, ?_⟩
    show (f x y).val = (x + y + 2) % 3
    have hmid : inJ b x c.2 := by unfold inJ at *; omega
    have e1 : (f x c.2).val = (x + c.2 + 2) % 3 := by
      apply goL (c.1 - x) x c.2 hmid
      · have : x + (c.1 - x) = c.1 := by omega
        rw [this]; exact hc.1
      · have : x + (c.1 - x) = c.1 := by omega
        rw [this]; exact hc.2
    apply goD (c.2 - y) x y hxy
    · have : y + (c.2 - y) = c.2 := by omega
      rw [this]; exact hmid
    · have : y + (c.2 - y) = c.2 := by omega
      rw [this]; exact e1
  · intro x y hv
    by_cases hj : inJ b x y
    · by_cases hm : (x,y) ∈ (Jf b).filter (fun c => (f c.1 c.2).val = (c.1 + c.2 + 2) % 3)
      · rw [colD_in hm]
        rw [Finset.mem_filter] at hm
        apply Fin.ext
        rw [col3_val]
        exact hm.2
      · rw [colD_out hm, ac_J hj]
        rw [Finset.mem_filter, mem_Jf] at hm
        apply Fin.ext
        rw [col3_val]
        have h1 : (f x y).val ≠ (x + y + 2) % 3 := fun h => hm ⟨hj, h⟩
        have := claimA' x y hj
        have := lt3 x y
        omega
    · rw [hf.2 x y hv hj]
      exact (colD_out (fun h => hj ((mem_Jf b _).1 (Finset.mem_filter.1 h).1))).symm

noncomputable def stpS (a c : Fin 3) : ℤ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if (a.val+1) % 3 = c.val then (1 : Int) else -1

noncomputable def windS (b : ℕ) (f : ℕ → ℕ → Fin 3) : Fin 2 × Fin 2 → ℤ := fun a =>
  let x := a.1.val*(b+3)+b
  let y := a.2.val*(b+3)+b
  (∑ i ∈ Finset.range 3, (stpS (f (x+i) y) (f (x+i+1) y) + stpS (f (x+3) (y+i)) (f (x+3) (y+i+1)) -
    stpS (f (x+i) (y+3)) (f (x+i+1) (y+3)) - stpS (f x (y+i)) (f x (y+i+1)))) / 6

noncomputable def loop (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  stpS (f x y) (f (x+1) y) + stpS (f (x+3) y) (f (x+3) (y+1)) -
    stpS (f x (y+3)) (f (x+1) (y+3)) - stpS (f x y) (f x (y+1))
  + (stpS (f (x+1) y) (f (x+2) y) + stpS (f (x+3) (y+1)) (f (x+3) (y+2)) -
    stpS (f (x+1) (y+3)) (f (x+2) (y+3)) - stpS (f x (y+1)) (f x (y+2)))
  + (stpS (f (x+2) y) (f (x+3) y) + stpS (f (x+3) (y+2)) (f (x+3) (y+3)) -
    stpS (f (x+2) (y+3)) (f (x+3) (y+3)) - stpS (f x (y+2)) (f x (y+3)))

theorem wsum (f : ℕ → ℕ → Fin 3) (x y : ℕ) :
    (∑ i ∈ Finset.range 3, (stpS (f (x+i) y) (f (x+i+1) y) + stpS (f (x+3) (y+i)) (f (x+3) (y+i+1)) -
    stpS (f (x+i) (y+3)) (f (x+i+1) (y+3)) - stpS (f x (y+i)) (f x (y+i+1)))) = loop f x y := by
  unfold loop
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

theorem stp_anti (c m : Fin 3) (h : c ≠ m) : stpS c m + stpS m c = 0 := by
  have h' : c.val ≠ m.val := fun e => h (Fin.ext e)
  have := c.isLt
  have := m.isLt
  unfold stpS
  split_ifs <;> omega

theorem loop00 (b : ℕ) (f : ℕ → ℕ → Fin 3) (hf : fitsP b f) : loop f b b = loop (ac b) b b := by
  have hfa := hf.2
  unfold loop
  simp (disch := first | (unfold inV; omega) | (unfold inJ; omega)) only [hfa]
  have k : ac b (b+3) (b+2) = ac b (b+2) (b+3) := by
    unfold ac; rw [col3_eq_iff]; unfold acv; split_ifs <;> omega
  rw [k]; ring

theorem loop11 (b : ℕ) (f : ℕ → ℕ → Fin 3) (hf : fitsP b f) :
    loop f (2*b+3) (2*b+3) = loop (ac b) (2*b+3) (2*b+3) := by
  have hfa := hf.2
  unfold loop
  simp (disch := first | (unfold inV; omega) | (unfold inJ; omega)) only [hfa]
  have k : ac b (2*b+3+1) (2*b+3) = ac b (2*b+3) (2*b+3+1) := by
    unfold ac; rw [col3_eq_iff]; unfold acv; split_ifs <;> omega
  rw [k]; ring

theorem loop10 (b : ℕ) (f : ℕ → ℕ → Fin 3) (hf : fitsP b f) :
    loop f (2*b+3) b = loop (ac b) (2*b+3) b := by
  have hfa := hf.2
  have hv : inV b (2*b+3) (b+3) := by unfold inV; omega
  have hv1 : inV b (2*b+3+1) (b+3) := by unfold inV; omega
  have hv2 : inV b (2*b+3) (b+2) := by unfold inV; omega
  have n1 := (hf.1 _ _ hv).1 hv1
  rw [hfa _ _ hv1 (by unfold inJ; omega)] at n1
  have n2 : ac b (2*b+3) (b+3) ≠ ac b (2*b+3+1) (b+3) := by
    unfold ac; rw [Ne, col3_eq_iff]; unfold acv; split_ifs <;> omega
  have k : ac b (2*b+3) (b+2) = ac b (2*b+3+1) (b+3) := by
    unfold ac; rw [col3_eq_iff]; unfold acv; split_ifs <;> omega
  unfold loop
  simp (disch := first | (unfold inV; omega) | (unfold inJ; omega)) only [hfa]
  rw [k]
  have a1 := stp_anti _ _ n1
  have a2 := stp_anti _ _ n2
  linarith

theorem loop01 (b : ℕ) (f : ℕ → ℕ → Fin 3) (hf : fitsP b f) :
    loop f b (2*b+3) = loop (ac b) b (2*b+3) := by
  have hfa := hf.2
  have hv : inV b (b+3) (2*b+3) := by unfold inV; omega
  have hv1 : inV b (b+3) (2*b+3+1) := by unfold inV; omega
  have n1 := (hf.1 _ _ hv).2 hv1
  rw [hfa _ _ hv1 (by unfold inJ; omega)] at n1
  have n2 : ac b (b+3) (2*b+3) ≠ ac b (b+3) (2*b+3+1) := by
    unfold ac; rw [Ne, col3_eq_iff]; unfold acv; split_ifs <;> omega
  have k : ac b (b+2) (2*b+3) = ac b (b+3) (2*b+3+1) := by
    unfold ac; rw [col3_eq_iff]; unfold acv; split_ifs <;> omega
  unfold loop
  simp (disch := first | (unfold inV; omega) | (unfold inJ; omega)) only [hfa]
  rw [k]
  have a1 := stp_anti _ _ n1
  have a2 := stp_anti _ _ n2
  linarith

theorem T_wind (b : ℕ) : ∀ f : ℕ → ℕ → Fin 3, fitsS b f → windS b f = windS b (ac b) := by
  intro f hf
  rw [fitsS_iff] at hf
  funext a
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := a
  unfold windS
  dsimp only
  rw [wsum, wsum]
  congr 1
  have e0 : 0*(b+3)+b = b := by omega
  have e1 : 1*(b+3)+b = 2*b+3 := by omega
  interval_cases i <;> interval_cases j
  · rw [e0]; exact loop00 b f hf
  · rw [e0, e1]; exact loop01 b f hf
  · rw [e0, e1]; exact loop10 b f hf
  · rw [e1]; exact loop11 b f hf

noncomputable def nonesN (y : List (Option (Fin 3))) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (y.filter (fun w => decide (w = none))).length

noncomputable def errsN (word : List (Fin 3)) (y : List (Option (Fin 3))) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((y.zip word).filter (fun w => decide (w.1 ≠ none ∧ w.1 ≠ some w.2))).length

theorem nonesN_nil : nonesN [] = 0 := by simp [nonesN]

theorem nonesN_none (y : List (Option (Fin 3))) : nonesN (none :: y) = nonesN y + 1 := by
  simp [nonesN, List.filter_cons]

theorem nonesN_some (k : Fin 3) (y : List (Option (Fin 3))) : nonesN (some k :: y) = nonesN y := by
  simp [nonesN, List.filter_cons]

theorem errsN_nil (word : List (Fin 3)) : errsN word [] = 0 := by simp [errsN]

theorem errsN_none (k : Fin 3) (word : List (Fin 3)) (y : List (Option (Fin 3))) :
    errsN (k :: word) (none :: y) = errsN word y := by
  simp [errsN, List.filter_cons]

theorem errsN_some (k k' : Fin 3) (word : List (Fin 3)) (y : List (Option (Fin 3))) :
    errsN (k :: word) (some k' :: y) = errsN word y + (if k' = k then 0 else 1) := by
  by_cases h : k' = k
  · simp [errsN, List.filter_cons, h]
  · simp [errsN, List.filter_cons, h]

theorem count_le (F G : ℕ × ℕ → Fin 3) (c : ℕ × ℕ) (hc : F c ≠ G c) :
    ∀ (bank : List (ℕ × ℕ)) (y : List (Option (Fin 3))), y.length = bank.length →
      bank.count c ≤ nonesN y + errsN (bank.map F) y + errsN (bank.map G) y := by
  intro bank
  induction bank with
  | nil => intro y _; simp
  | cons w bank ih =>
    intro y hy
    cases y with
    | nil => simp at hy
    | cons o y =>
      have ih' := ih y (by simpa using hy)
      rw [List.map_cons, List.map_cons]
      have hcnt : (w :: bank).count c ≤ bank.count c + (if w = c then 1 else 0) := by
        by_cases hw : w = c
        · subst hw; simp
        · rw [List.count_cons_of_ne hw]; omega
      cases o with
      | none =>
        rw [nonesN_none, errsN_none, errsN_none]
        split_ifs at hcnt <;> omega
      | some k =>
        rw [nonesN_some, errsN_some, errsN_some]
        by_cases hw : w = c
        · subst hw
          rw [if_pos rfl] at hcnt
          by_cases h1 : k = F w
          · have h2 : k ≠ G w := fun h => hc (h1.symm.trans h)
            rw [if_pos h1, if_neg h2]; omega
          · rw [if_neg h1]; omega
        · rw [if_neg hw] at hcnt
          omega

def mk (F G : ℕ × ℕ → Fin 3) (c : ℕ × ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List (Option (Fin 3))
  | [], _, _ => []
  | w :: B, e1, e2 =>
    if w = c then
      (if 0 < e1 then none :: mk F G c B (e1-1) e2
       else if 0 < e2 then some (G c) :: mk F G c B e1 (e2-1)
       else some (F c) :: mk F G c B e1 e2)
    else some (F w) :: mk F G c B e1 e2

theorem mk_spec (F G : ℕ × ℕ → Fin 3) (c : ℕ × ℕ) :
    ∀ (B : List (ℕ × ℕ)) (e1 e2 : ℕ), (∀ w ∈ B, w ≠ c → F w = G w) →
      (mk F G c B e1 e2).length = B.length ∧ nonesN (mk F G c B e1 e2) ≤ e1 ∧
      errsN (B.map F) (mk F G c B e1 e2) ≤ e2 ∧
      errsN (B.map G) (mk F G c B e1 e2) + e1 + e2 ≤ max (B.count c) (e1 + e2) := by
  intro B
  induction B with
  | nil =>
    intro e1 e2 _
    simp [mk, nonesN_nil, errsN_nil]
  | cons w B ih =>
    intro e1 e2 hFG
    have hFG' : ∀ w' ∈ B, w' ≠ c → F w' = G w' := fun w' hw' => hFG w' (List.mem_cons_of_mem _ hw')
    rw [List.map_cons, List.map_cons]
    by_cases hw : w = c
    · subst hw
      rw [List.count_cons_self]
      by_cases h1 : 0 < e1
      · have e : mk F G w (w :: B) e1 e2 = none :: mk F G w B (e1-1) e2 := by
          simp [mk, h1]
        rw [e, nonesN_none, errsN_none, errsN_none, List.length_cons, List.length_cons]
        obtain ⟨i1, i2, i3, i4⟩ := ih (e1-1) e2 hFG'
        refine ⟨by omega, by omega, by omega, by omega⟩
      · by_cases h2 : 0 < e2
        · have e : mk F G w (w :: B) e1 e2 = some (G w) :: mk F G w B e1 (e2-1) := by
            simp [mk, h1, h2]
          rw [e, nonesN_some, errsN_some, errsN_some, List.length_cons, List.length_cons]
          obtain ⟨i1, i2, i3, i4⟩ := ih e1 (e2-1) hFG'
          rw [if_pos rfl]
          refine ⟨by omega, by omega, ?_, by omega⟩
          split_ifs <;> omega
        · have e : mk F G w (w :: B) e1 e2 = some (F w) :: mk F G w B e1 e2 := by
            simp [mk, h1, h2]
          rw [e, nonesN_some, errsN_some, errsN_some, List.length_cons, List.length_cons]
          obtain ⟨i1, i2, i3, i4⟩ := ih e1 e2 hFG'
          rw [if_pos rfl]
          refine ⟨by omega, by omega, by omega, ?_⟩
          split_ifs <;> omega
    · have e : mk F G c (w :: B) e1 e2 = some (F w) :: mk F G c B e1 e2 := by
        simp [mk, hw]
      rw [e, nonesN_some, errsN_some, errsN_some, List.length_cons, List.length_cons,
        List.count_cons_of_ne hw]
      obtain ⟨i1, i2, i3, i4⟩ := ih e1 e2 hFG'
      rw [if_pos rfl, if_pos (hFG w List.mem_cons_self hw)]
      refine ⟨by omega, by omega, by omega, by omega⟩

theorem sum_count_le (Fr : Finset (ℕ × ℕ)) (m : ℕ × ℕ → ℕ) (B : List (ℕ × ℕ))
    (h : ∀ c ∈ Fr, m c ≤ B.count c) : ∑ c ∈ Fr, m c ≤ B.length := by
  have h1 : ∑ c ∈ Fr, m c ≤ ∑ c ∈ Fr, B.count c := Finset.sum_le_sum h
  have h2 : ∀ B : List (ℕ × ℕ), ∑ c ∈ Fr, B.count c ≤ B.length := by
    intro B
    induction B with
    | nil => simp
    | cons w B ih =>
      have e : ∀ c, (w :: B).count c = B.count c + (if w = c then 1 else 0) := by
        intro c
        by_cases hw : w = c
        · subst hw; simp
        · rw [List.count_cons_of_ne hw, if_neg hw]; rfl
      have h3 : ∑ c ∈ Fr, (if w = c then 1 else 0) ≤ 1 := by
        rw [Finset.sum_ite_eq]; split_ifs <;> omega
      calc ∑ c ∈ Fr, (w :: B).count c
          = ∑ c ∈ Fr, B.count c + ∑ c ∈ Fr, (if w = c then 1 else 0) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun c _ => e c)
        _ ≤ B.length + 1 := Nat.add_le_add ih h3
        _ = (w :: B).length := by simp
  exact le_trans h1 (h2 B)

end PEqualNP.Outside.L_lib_2747

namespace PEqualNP.Outside.L_lib_2747
open Finset

abbrev Yy := List (Option (Fin 3))
abbrev Cc := ℕ → ℕ → Fin 3

def wrd (c : Cc) (bank : List (ℕ × ℕ)) : List (Fin 3) := bank.map fun v => c v.1 v.2

def hh (P : List Yy → List (ℕ × ℕ)) (c : Cc) : ℕ → List Yy
  | 0 => []
  | t + 1 => hh P c t ++ [(wrd c (P (hh P c t))).map some]

def hist (y : ℕ → Yy) (i : ℕ) : List Yy := List.ofFn (fun j : Fin i => y j.val)

theorem hist_succ (y : ℕ → Yy) (i : ℕ) : hist y (i + 1) = hist y i ++ [y i] := by
  unfold hist; rw [List.ofFn_succ_last]; rfl

theorem hist_congr (y y' : ℕ → Yy) (i : ℕ) (h : ∀ j < i, y j = y' j) : hist y i = hist y' i := by
  unfold hist; congr 1; funext j; exact h j j.isLt

def tr (P : List Yy → List (ℕ × ℕ)) (c : Cc) (t : ℕ) : Yy := (wrd c (P (hh P c t))).map some

theorem hist_tr (P : List Yy → List (ℕ × ℕ)) (c : Cc) (t : ℕ) : hist (tr P c) t = hh P c t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hist_succ, ih]; rfl

theorem run_ex (b : ℕ) : ∀ (S : Finset ℕ) (lo w : ℕ), S.card ≤ b → 0 < w →
    ∃ lo' w', lo ≤ lo' ∧ lo' + w' ≤ lo + w ∧ 0 < w' ∧ w ≤ w' * (b + 1) ∧ ∀ s ∈ S, ¬ (lo' ≤ s ∧ s + 1 < lo' + w') := by
  induction b with
  | zero =>
    intro S lo w hS hw
    have : S = ∅ := card_eq_zero.1 (by omega)
    subst this
    exact ⟨lo, w, le_rfl, le_rfl, hw, by omega, by simp⟩
  | succ b ih =>
    intro S lo w hS hw
    let q := (w + (b + 1)) / (b + 2)
    have hq1 : w ≤ q * (b + 2) := by
      have := Nat.div_add_mod (w + (b + 1)) (b + 2)
      have h2 := Nat.mod_lt (w + (b + 1)) (show 0 < b + 2 by omega)
      have e : (b + 2) * ((w + (b + 1)) / (b + 2)) = q * (b + 2) := Nat.mul_comm _ _
      omega
    have hq2 : (q - 1) * (b + 2) < w := by
      have hle : q * (b + 2) ≤ w + (b + 1) := Nat.div_mul_le_self _ _
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h]; simpa using hw
      · obtain ⟨q', e⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        rw [e] at hle ⊢
        rw [Nat.add_mul] at hle
        simp only [Nat.add_sub_cancel]; omega
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h] at hq1; omega
      · exact h
    have hqw : q ≤ w := by
      have : q * 1 ≤ (q - 1) * (b + 2) + 1 := by
        obtain ⟨q', e⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        rw [e]; simp only [Nat.add_sub_cancel]; nlinarith
      omega
    by_cases hno : ∀ s ∈ S, ¬ (lo ≤ s ∧ s + 1 < lo + q)
    · exact ⟨lo, q, le_rfl, by omega, hq0, hq1, hno⟩
    · push Not at hno
      obtain ⟨s, hs, h1, h2⟩ := hno
      obtain ⟨lo', w', a1, a2, a3, a4, a5⟩ := ih (S.erase s) (s + 1) (w - (s + 1 - lo)) (by rw [card_erase_of_mem hs]; omega) (by omega)
      refine ⟨lo', w', by omega, by omega, a3, ?_, fun s' hs' => ?_⟩
      · have e1 : w ≤ w' * (b + 1) + (q - 1) := by omega
        have e2 : w * (b + 2) ≤ (w' * (b + 1) + (q - 1)) * (b + 2) := Nat.mul_le_mul_right _ e1
        by_contra hcon
        push Not at hcon
        have e3 : w' * (b + 1 + 1) * (b + 1) ≤ w * (b + 1) - (b + 1) := by
          have : w' * (b + 1 + 1) + 1 ≤ w := hcon
          have := Nat.mul_le_mul_right (b + 1) this
          rw [Nat.add_mul] at this; omega
        have e4 : (w' * (b + 1) + (q - 1)) * (b + 2) = w' * (b + 1 + 1) * (b + 1) + (q - 1) * (b + 2) := by ring
        have e5 : w * (b + 2) = w * (b + 1) + w := by ring
        omega
      · by_cases he : s' = s
        · subst he; omega
        · exact a5 s' (mem_erase.2 ⟨he, hs'⟩)

section Lower
variable (J : Finset (ℕ × ℕ)) (P : List Yy → List (ℕ × ℕ)) (hP : ∀ h, ∀ v ∈ P h, v ∈ J) (c : ℕ → Cc) (s : ℕ → ℕ × ℕ) (M : ℕ)
  (hs : ∀ m < M, ∀ v ∈ J, v ≠ s m → c m v.1 v.2 = c (m + 1) v.1 v.2) (inj : ∀ m < M, ∀ m' < M, s m = s m' → m = m')

include hP hs in
theorem const_run (h : List Yy) (lo w : ℕ) (hw : lo + w ≤ M + 1)
    (hcut : ∀ m, lo ≤ m → m + 1 < lo + w → s m ∉ P h) : ∀ m, lo ≤ m → m < lo + w → wrd (c m) (P h) = wrd (c lo) (P h) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; rfl
  | succ m hm ih =>
    intro hlt
    rw [← ih (by omega)]
    unfold wrd
    refine List.map_congr_left fun v hv => ?_
    exact (hs m (by omega) v (hP _ v hv) (fun e => hcut m hm hlt (e ▸ hv))).symm

include hP hs inj in
theorem chain_run (B : ℕ → ℕ) (T : ℕ) (hB : ∀ t < T, ∀ m ≤ M, (P (hh P (c m) t)).length ≤ B t) :
    ∀ t ≤ T, ∃ lo w, 0 < w ∧ lo + w ≤ M + 1 ∧ M + 1 ≤ w * ∏ i ∈ range t, (1 + B i) ∧
      ∀ m, lo ≤ m → m < lo + w → hh P (c m) t = hh P (c lo) t := by
  classical
  intro t
  induction t with
  | zero => intro _; exact ⟨0, M + 1, by omega, by omega, by simp, fun _ _ _ => rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨lo, w, a1, a2, a3, a4⟩ := ih (by omega)
    let h := hh P (c lo) t
    let S : Finset ℕ := (range M).filter fun m => s m ∈ P h
    have hS : S.card ≤ B t := by
      refine le_trans ?_ (hB t (by omega) lo (by omega))
      refine le_trans ?_ (List.toFinset_card_le (P h))
      exact card_le_card_of_injOn s (fun m hm => by simpa using (mem_filter.1 (mem_coe.1 hm)).2)
        (fun m hm m' hm' e => inj m (mem_range.1 (mem_filter.1 (mem_coe.1 hm)).1) m' (mem_range.1 (mem_filter.1 (mem_coe.1 hm')).1) e)
    obtain ⟨lo', w', b1, b2, b3, b4, b5⟩ := run_ex (B t) S lo w hS a1
    refine ⟨lo', w', b3, by omega, ?_, ?_⟩
    · rw [prod_range_succ]
      calc M + 1 ≤ w * ∏ i ∈ range t, (1 + B i) := a3
        _ ≤ (w' * (B t + 1)) * ∏ i ∈ range t, (1 + B i) := Nat.mul_le_mul_right _ b4
        _ = _ := by ring
    · have hl := a4 lo' (by omega) (by omega)
      have cr := const_run J P hP c s M hs h lo' w' (by omega) (fun m h1 h2 hmem =>
        b5 m (mem_filter.2 ⟨mem_range.2 (by omega), hmem⟩) ⟨h1, h2⟩)
      intro m h1 h2
      simp only [hh]
      rw [a4 m (by omega) (by omega), hl]
      rw [cr m h1 h2]
end Lower

def cel (b k : ℕ) : ℕ × ℕ := (b + 3 + k / (b + 1), b + 3 + k % (b + 1))
def swp (v : ℕ × ℕ) : ℕ × ℕ := (v.2, v.1)
def rk (b : ℕ) (v : ℕ × ℕ) : ℕ := (v.1 - (b + 3)) * (b + 1) + (v.2 - (b + 3))

theorem cel_inJ {b k : ℕ} (h : k < (b + 1) ^ 2) : inJ b (cel b k).1 (cel b k).2 := by
  unfold inJ cel
  have h1 : k % (b + 1) < b + 1 := Nat.mod_lt _ (by omega)
  have h2 : k / (b + 1) < b + 1 := Nat.div_lt_of_lt_mul (by rw [pow_two] at h; exact h)
  dsimp only
  generalize k / (b + 1) = q at *
  generalize k % (b + 1) = r at *
  omega

theorem rk_cel {b k : ℕ} : rk b (cel b k) = k := by
  unfold rk cel
  dsimp only
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.mul_comm]
  exact Nat.div_add_mod k (b + 1)

theorem cel_rk {b : ℕ} {v : ℕ × ℕ} (h : inJ b v.1 v.2) : cel b (rk b v) = v := by
  unfold inJ at h
  unfold rk cel
  have e2 : (v.2 - (b + 3)) < b + 1 := by omega
  have d : ((v.1 - (b + 3)) * (b + 1) + (v.2 - (b + 3))) / (b + 1) = v.1 - (b + 3) := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt e2, add_zero]
  have m : ((v.1 - (b + 3)) * (b + 1) + (v.2 - (b + 3))) % (b + 1) = v.2 - (b + 3) := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt e2]
  rw [d, m]
  ext <;> dsimp only <;> omega

theorem rk_lt {b : ℕ} {v : ℕ × ℕ} (h : inJ b v.1 v.2) : rk b v < (b + 1) ^ 2 := by
  unfold inJ at h; unfold rk
  have h1 : v.1 - (b + 3) ≤ b := by omega
  have := Nat.mul_le_mul_right (b + 1) h1
  rw [pow_two, Nat.add_mul b 1]; omega

theorem rk_le_iff {b : ℕ} {v w : ℕ × ℕ} (hv : inJ b v.1 v.2) (hw : inJ b w.1 w.2) :
    rk b v ≤ rk b w ↔ v.1 < w.1 ∨ (v.1 = w.1 ∧ v.2 ≤ w.2) := by
  unfold inJ at hv hw
  unfold rk
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    rcases lt_or_eq_of_le hcon.1 with g | g
    · have := Nat.mul_le_mul_right (b + 1) (show w.1 - (b + 3) + 1 ≤ v.1 - (b + 3) by omega)
      rw [Nat.add_mul] at this; omega
    · have := hcon.2 g.symm; rw [g] at h; omega
  · rintro (h | ⟨h, h'⟩)
    · have := Nat.mul_le_mul_right (b + 1) (show v.1 - (b + 3) + 1 ≤ w.1 - (b + 3) by omega)
      rw [Nat.add_mul] at this; omega
    · rw [h]; omega

def pre (b m : ℕ) : Finset (ℕ × ℕ) := (Jf b).filter fun v => rk b v < m

theorem mem_pre {b m : ℕ} {v : ℕ × ℕ} : v ∈ pre b m ↔ inJ b v.1 v.2 ∧ rk b v < m := by
  unfold pre; rw [mem_filter, mem_Jf]

def box (b : ℕ) (G : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := (Jf b).filter fun v => ∃ w ∈ G, v.1 ≤ w.1 ∧ v.2 ≤ w.2

theorem mem_box {b : ℕ} {G : Finset (ℕ × ℕ)} {v : ℕ × ℕ} : v ∈ box b G ↔ inJ b v.1 v.2 ∧ ∃ w ∈ G, v.1 ≤ w.1 ∧ v.2 ≤ w.2 := by
  unfold box; rw [mem_filter, mem_Jf]

theorem box_down (b : ℕ) (G : Finset (ℕ × ℕ)) : IsDown b (box b G) := by
  intro c hc
  obtain ⟨h1, w, hw, h2, h3⟩ := mem_box.1 hc
  exact ⟨h1, fun x y hxy hx hy => mem_box.2 ⟨hxy, w, hw, by dsimp only; omega, by dsimp only; omega⟩⟩

theorem pre_box (b m : ℕ) (hm : m ≤ (b + 1) ^ 2) : ∃ G : Finset (ℕ × ℕ), (∀ v ∈ G, inJ b v.1 v.2) ∧ G.card ≤ 2 ∧ pre b m = box b G := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · refine ⟨∅, by simp, by simp, ?_⟩
    ext v; rw [mem_pre, mem_box]; simp [h0]
  · let u := cel b (m - 1)
    have hu : inJ b u.1 u.2 := cel_inJ (by omega)
    have hru : rk b u = m - 1 := rk_cel
    have key : ∀ v : ℕ × ℕ, inJ b v.1 v.2 → (rk b v < m ↔ v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 ≤ u.2)) := fun v hv => by
      rw [← rk_le_iff hv hu, hru]; omega
    by_cases hx : u.1 = b + 3
    · refine ⟨{u}, by simpa using hu, by simp, ?_⟩
      ext v; rw [mem_pre, mem_box]
      refine and_congr_right fun hv => ?_
      rw [key v hv]
      unfold inJ at hv
      simp only [mem_singleton, exists_eq_left]; omega
    · refine ⟨{u, (u.1 - 1, 2 * b + 3)}, ?_, card_le_two, ?_⟩
      · intro v hv
        rw [mem_insert, mem_singleton] at hv
        rcases hv with h | h
        · rw [h]; exact hu
        · rw [h]; unfold inJ at hu ⊢; dsimp only; omega
      · ext v; rw [mem_pre, mem_box]
        refine and_congr_right fun hv => ?_
        rw [key v hv]
        unfold inJ at hv hu
        simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]; omega

def rr (b : ℕ) (D : Finset (ℕ × ℕ)) : ℕ := D.sup fun v => rk b v + 1
def rc (b : ℕ) (D : Finset (ℕ × ℕ)) : ℕ := D.sup fun v => rk b (swp v) + 1

theorem inJ_swp {b : ℕ} {v : ℕ × ℕ} (h : inJ b v.1 v.2) : inJ b (swp v).1 (swp v).2 := by unfold inJ swp at *; dsimp only; omega

theorem rr_le {b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsDown b D) : rr b D ≤ (b + 1) ^ 2 :=
  Finset.sup_le fun v hv => rk_lt (hD v hv).1
theorem rc_le {b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsDown b D) : rc b D ≤ (b + 1) ^ 2 :=
  Finset.sup_le fun v hv => rk_lt (inJ_swp (hD v hv).1)

def sit (b k : ℕ) : List (ℕ × ℕ) :=
  if k - 1 < (b + 1) ^ 2 then
    (if (cel b (k - 1)).1 + 1 ≤ 2 * b + 3 then [cel b (k - 1), ((cel b (k - 1)).1 + 1, b + 3)] else [cel b (k - 1)])
  else []

theorem sit_len (b k : ℕ) : (sit b k).length ≤ 2 := by unfold sit; split_ifs <;> simp

theorem sit_J {b k : ℕ} : ∀ v ∈ sit b k, inJ b v.1 v.2 := by
  intro v hv
  unfold sit at hv
  split_ifs at hv with h1 h2
  · have hu := cel_inJ h1
    rw [List.mem_cons, List.mem_singleton] at hv
    rcases hv with h | h
    · rw [h]; exact hu
    · rw [h]; unfold inJ at hu ⊢; dsimp only; omega
  · rw [List.mem_singleton] at hv; rw [hv]; exact cel_inJ h1
  · simp at hv

theorem thr_iff {b k : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsDown b D) (hk : 0 < k) : k ≤ rr b D ↔ ∃ v ∈ sit b k, v ∈ D := by
  have e : k ≤ rr b D ↔ ∃ v ∈ D, k ≤ rk b v + 1 := by
    unfold rr; rw [Finset.le_sup_iff (by simpa using hk)]
  rw [e]
  constructor
  · rintro ⟨v, hv, hkv⟩
    have hvJ := (hD v hv).1
    have hlt : k - 1 < (b + 1) ^ 2 := by have := rk_lt hvJ; omega
    have hu := cel_inJ hlt
    have hru : rk b (cel b (k - 1)) ≤ rk b v := by rw [rk_cel]; omega
    have hJ := hvJ
    unfold inJ at hvJ hu
    unfold sit
    rw [if_pos hlt]
    rcases (rk_le_iff (by unfold inJ; exact hu) hJ).1 hru with g | ⟨g, g'⟩
    · rw [if_pos (by omega)]
      refine ⟨((cel b (k - 1)).1 + 1, b + 3), by simp, (hD v hv).2 ((cel b (k - 1)).1 + 1) (b + 3) (by unfold inJ; omega) (by omega) (by omega)⟩
    · refine ⟨cel b (k - 1), by split_ifs <;> simp, ?_⟩
      exact (hD v hv).2 (cel b (k - 1)).1 (cel b (k - 1)).2 (by unfold inJ; exact hu) (by omega) g'
  · rintro ⟨v, hv, hvD⟩
    have hvJ := (hD v hvD).1
    refine ⟨v, hvD, ?_⟩
    unfold sit at hv
    split_ifs at hv with h1 h2
    · rw [List.mem_cons, List.mem_singleton] at hv
      rcases hv with h | h
      · rw [h, rk_cel]; omega
      · have : rk b (cel b (k - 1)) ≤ rk b v := (rk_le_iff (cel_inJ h1) hvJ).2 (by rw [h]; left; dsimp only; omega)
        rw [rk_cel] at this; omega
    · rw [List.mem_singleton] at hv; rw [hv, rk_cel]; omega
    · simp at hv

def tD (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := D.image swp
theorem swp_swp (v : ℕ × ℕ) : swp (swp v) = v := rfl
theorem mem_tD {D : Finset (ℕ × ℕ)} {v : ℕ × ℕ} : v ∈ tD D ↔ swp v ∈ D := by
  unfold tD; rw [mem_image]
  exact ⟨fun ⟨w, hw, e⟩ => by rw [← e, swp_swp]; exact hw, fun h => ⟨swp v, h, swp_swp v⟩⟩
theorem tD_down {b : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsDown b D) : IsDown b (tD D) := by
  intro c hc
  rw [mem_tD] at hc
  obtain ⟨h1, h2⟩ := hD _ hc
  refine ⟨inJ_swp h1, fun x y hxy hx hy => mem_tD.2 (h2 y x (by unfold inJ at *; omega) hy hx)⟩
theorem rc_eq (b : ℕ) (D : Finset (ℕ × ℕ)) : rc b D = rr b (tD D) := by
  unfold rc rr tD; rw [sup_image]; rfl

def bothS (b k1 k2 : ℕ) : List (ℕ × ℕ) := sit b k1 ++ (sit b k2).map swp

theorem rank_eq {b : ℕ} {D D' : Finset (ℕ × ℕ)} (hD : IsDown b D) (hD' : IsDown b D')
    (hb : ∃ G : Finset (ℕ × ℕ), G.card ≤ 2 ∧ (∀ v ∈ G, inJ b v.1 v.2) ∧ D = box b G) (h1 : rr b D = rr b D') (h2 : rc b D = rc b D') : D ⊆ D' := by
  classical
  obtain ⟨G, hG2, hGJ, hG⟩ := hb
  rcases D.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; exact empty_subset _
  have hGD : ∀ g ∈ G, g ∈ D := fun g hg => by rw [hG]; exact mem_box.2 ⟨hGJ g hg, g, hg, le_rfl, le_rfl⟩
  obtain ⟨u, huD, hu⟩ := exists_mem_eq_sup D hne (fun v => rk b v + 1)
  obtain ⟨v, hvD, hv⟩ := exists_mem_eq_sup D hne (fun v => rk b (swp v) + 1)
  have umax : ∀ w ∈ D, rk b w ≤ rk b u := fun w hw => by
    have := le_sup (f := fun v => rk b v + 1) hw; rw [hu] at this; omega
  have vmax : ∀ w ∈ D, rk b (swp w) ≤ rk b (swp v) := fun w hw => by
    have := le_sup (f := fun v => rk b (swp v) + 1) hw; rw [hv] at this; omega
  have D'ne : D'.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    have : rr b D' = 0 := by rw [h]; rfl
    have : rr b D = rk b u + 1 := hu
    omega
  have huD' : u ∈ D' := by
    obtain ⟨u', hu'D, hu'⟩ := exists_mem_eq_sup D' D'ne (fun v => rk b v + 1)
    have : rk b u = rk b u' := by
      have a1 : rr b D = rk b u + 1 := hu
      have a2 : rr b D' = rk b u' + 1 := hu'
      omega
    rw [← cel_rk (hD u huD).1, this, cel_rk (hD' u' hu'D).1]; exact hu'D
  have hvD' : v ∈ D' := by
    obtain ⟨u', hu'D, hu'⟩ := exists_mem_eq_sup D' D'ne (fun v => rk b (swp v) + 1)
    have : rk b (swp v) = rk b (swp u') := by
      have a1 : rc b D = rk b (swp v) + 1 := hv
      have a2 : rc b D' = rk b (swp u') + 1 := hu'
      omega
    have e : swp v = swp u' := by
      rw [← cel_rk (inJ_swp (hD v hvD).1), this, cel_rk (inJ_swp (hD' u' hu'D).1)]
    have : v = u' := by rw [← swp_swp v, e, swp_swp]
    rw [this]; exact hu'D
  have huG : u ∈ G := by
    have := huD; rw [hG] at this
    obtain ⟨_, g, hg, g1, g2⟩ := mem_box.1 this
    have a := (rk_le_iff (hGJ g hg) (hD u huD).1).1 (umax g (hGD g hg))
    have : u = g := Prod.ext (by omega) (by omega)
    rw [this]; exact hg
  have hvG : v ∈ G := by
    have := hvD; rw [hG] at this
    obtain ⟨_, g, hg, g1, g2⟩ := mem_box.1 this
    have a := (rk_le_iff (inJ_swp (hGJ g hg)) (inJ_swp (hD v hvD).1)).1 (vmax g (hGD g hg))
    unfold swp at a; dsimp only at a
    have : v = g := Prod.ext (by omega) (by omega)
    rw [this]; exact hg
  intro w hw
  have hwJ := (hD w hw).1
  have hwG := hw; rw [hG] at hwG
  obtain ⟨_, g, hg, g1, g2⟩ := mem_box.1 hwG
  have hcov : (w.1 ≤ u.1 ∧ w.2 ≤ u.2) ∨ (w.1 ≤ v.1 ∧ w.2 ≤ v.2) := by
    by_cases huv : u = v
    · left
      have a := (rk_le_iff hwJ (hD u huD).1).1 (umax w hw)
      have c := (rk_le_iff (inJ_swp hwJ) (inJ_swp (hD v hvD).1)).1 (vmax w hw)
      unfold swp at c; dsimp only at c
      rw [← huv] at c; omega
    · have : g = u ∨ g = v := by
        by_contra hcon
        push Not at hcon
        have : ({g, u, v} : Finset (ℕ × ℕ)).card ≤ G.card := card_le_card (by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with h | h | h <;> rw [h] <;> assumption)
        rw [card_insert_of_notMem (by simp [hcon.1, hcon.2]), card_pair huv] at this
        omega
      rcases this with h | h
      · left; rw [← h]; exact ⟨g1, g2⟩
      · right; rw [← h]; exact ⟨g1, g2⟩
  rcases hcov with h | h
  · exact (hD' u huD').2 w.1 w.2 hwJ h.1 h.2
  · exact (hD' v hvD').2 w.1 w.2 hwJ h.1 h.2

end PEqualNP.Outside.L_lib_2747

namespace PEqualNP.Outside.L_lib_2747
open Finset

def SpD (b : ℕ) (D : Finset (ℕ × ℕ)) : Prop := ∃ G : Finset (ℕ × ℕ), G.card ≤ 2 ∧ (∀ v ∈ G, inJ b v.1 v.2) ∧ D = box b G
theorem SpD.down {b : ℕ} {D : Finset (ℕ × ℕ)} (h : SpD b D) : IsDown b D := by
  obtain ⟨G, _, _, e⟩ := h; rw [e]; exact box_down b G

def Lg (P : List Yy → List (ℕ × ℕ)) (R f z : ℕ) (y : ℕ → Yy) (c : Cc) : Prop :=
  ∀ i : Fin R, (y i.val).length = (P (hist y i.val)).length ∧
    (if i.val + 1 = R then nonesN (y i.val) ≤ z ∧ errsN (wrd c (P (hist y i.val))) (y i.val) ≤ f
      else y i.val = (wrd c (P (hist y i.val))).map some)

theorem nones_some (w : List (Fin 3)) : nonesN (w.map some) = 0 := by
  induction w with
  | nil => exact nonesN_nil
  | cons k w ih => rw [List.map_cons, nonesN_some, ih]

theorem errs_some (w : List (Fin 3)) : errsN w (w.map some) = 0 := by
  induction w with
  | nil => exact errsN_nil _
  | cons k w ih => rw [List.map_cons, errsN_some, ih]; simp

theorem tr_legal (P : List Yy → List (ℕ × ℕ)) (R f z : ℕ) (c : Cc) : Lg P R f z (tr P c) c := by
  intro i
  rw [hist_tr]
  refine ⟨by simp [tr, wrd], ?_⟩
  split_ifs
  · exact ⟨by unfold tr; rw [nones_some]; omega, by unfold tr; rw [errs_some]; omega⟩
  · rfl

theorem hh_inj (P : List Yy → List (ℕ × ℕ)) (c c' : Cc) (T : ℕ) (h : hh P c T = hh P c' T) :
    ∀ i < T, hh P c i = hh P c' i ∧ tr P c i = tr P c' i := by
  induction T with
  | zero => intro i hi; omega
  | succ T ih =>
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with g | g
    · exact ih h1 i g
    · subst g; exact ⟨h1, (List.cons.inj h2).1⟩

theorem colD_iff {b : ℕ} {D D' : Finset (ℕ × ℕ)} {v : ℕ × ℕ} (hv : inJ b v.1 v.2) :
    colD b D v.1 v.2 = colD b D' v.1 v.2 ↔ (v ∈ D ↔ v ∈ D') := by
  unfold colD cv
  rw [col3_eq_iff]
  have e : ((v.1, v.2) : ℕ × ℕ) = v := rfl
  rw [e, acv_J hv]
  by_cases h1 : v ∈ D <;> by_cases h2 : v ∈ D' <;> simp [h1, h2] <;> omega

theorem lower (b T f z : ℕ) (B : ℕ → ℕ) (P : List Yy → List (ℕ × ℕ)) (hP : ∀ h, ∀ v ∈ P h, inJ b v.1 v.2)
    (hlen : ∀ D, SpD b D → ∀ y, Lg P (T + 1) f z y (colD b D) → ∀ i < T + 1, (P (hist y i)).length ≤ B i)
    (sep : ∀ D D', SpD b D → SpD b D' → ∀ y, Lg P (T + 1) f z y (colD b D) → Lg P (T + 1) f z y (colD b D') →
      ∀ v : ℕ × ℕ, inJ b v.1 v.2 → colD b D v.1 v.2 = colD b D' v.1 v.2) :
    (b + 1) ^ 2 + 1 ≤ (∏ i ∈ range T, (1 + B i)) * (1 + B T / (2 * f + z + 1)) := by
  let M := (b + 1) ^ 2
  let c : ℕ → Cc := fun m => colD b (pre b m)
  have hsp : ∀ m ≤ M, SpD b (pre b m) := fun m hm => by
    obtain ⟨G, h1, h2, h3⟩ := pre_box b m hm
    exact ⟨G, h2, h1, h3⟩
  have hmem : ∀ m < M, ∀ v : ℕ × ℕ, inJ b v.1 v.2 → v ≠ cel b m → (v ∈ pre b m ↔ v ∈ pre b (m + 1)) := by
    intro m hm v hv hne
    rw [mem_pre, mem_pre]
    have : rk b v ≠ m := fun e => hne (by rw [← e, cel_rk hv])
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hs : ∀ m < M, ∀ v ∈ Jf b, v ≠ cel b m → c m v.1 v.2 = c (m + 1) v.1 v.2 := fun m hm v hv hne => by
    rw [mem_Jf] at hv
    exact (colD_iff hv).2 (hmem m hm v hv hne)
  have hlen' : ∀ t < T + 1, ∀ m ≤ M, (P (hh P (c m) t)).length ≤ B t := fun t ht m hm => by
    have := hlen _ (hsp m hm) (tr P (c m)) (tr_legal P _ f z _) t ht
    rwa [hist_tr] at this
  have inj : ∀ m < M, ∀ m' < M, cel b m = cel b m' → m = m' := fun m _ m' _ e => by
    rw [← rk_cel (b := b) (k := m), e, rk_cel]
  obtain ⟨lo, w, a1, a2, a3, a4⟩ := chain_run (Jf b) P (fun h v hv => (mem_Jf b v).2 (hP h v hv)) c (cel b) M hs inj B T
    (fun t ht m hm => hlen' t (by omega) m hm) T le_rfl
  let h := hh P (c lo) T
  have hcount : ∀ m ∈ Ico lo (lo + w - 1), 2 * f + z + 1 ≤ (P h).count (cel b m) := by
    intro m hm
    rw [mem_Ico] at hm
    by_contra hcon
    push Not at hcon
    have hmM : m < M := by omega
    have e1 : hh P (c m) T = h := a4 m (by omega) (by omega)
    have e2 : hh P (c (m + 1)) T = h := a4 (m + 1) (by omega) (by omega)
    let F : ℕ × ℕ → Fin 3 := fun v => c m v.1 v.2
    let G : ℕ × ℕ → Fin 3 := fun v => c (m + 1) v.1 v.2
    obtain ⟨k1, k2, k3, k4⟩ := mk_spec F G (cel b m) (P h) z f (fun v hv hne => hs m hmM v ((mem_Jf b v).2 (hP _ v hv)) hne)
    let y : ℕ → Yy := fun i => if i < T then tr P (c m) i else mk F G (cel b m) (P h) z f
    have hy : ∀ i ≤ T, hist y i = hh P (c m) i := fun i hi => by
      rw [← hist_tr]
      exact hist_congr _ _ _ fun j hj => by dsimp only [y]; rw [if_pos (by omega)]
    have yT : y T = mk F G (cel b m) (P h) z f := by dsimp only [y]; rw [if_neg (by omega)]
    have hi := hh_inj P (c m) (c (m + 1)) T (e1.trans e2.symm)
    have L1 : Lg P (T + 1) f z y (c m) := by
      intro i
      rw [hy i.val (by omega)]
      by_cases hiT : i.val = T
      · rw [hiT, e1, yT, if_pos rfl]
        exact ⟨k1, k2, k3⟩
      · have : y i.val = tr P (c m) i.val := by dsimp only [y]; rw [if_pos (by omega)]
        rw [this, if_neg (by omega)]
        exact ⟨by simp [tr, wrd], rfl⟩
    have L2 : Lg P (T + 1) f z y (c (m + 1)) := by
      intro i
      rw [hy i.val (by omega)]
      by_cases hiT : i.val = T
      · rw [hiT, e1, yT, if_pos rfl]
        refine ⟨k1, k2, ?_⟩
        change errsN ((P h).map G) _ ≤ f
        have : max ((P h).count (cel b m)) (z + f) ≤ z + 2 * f := by omega
        omega
      · have : y i.val = tr P (c m) i.val := by dsimp only [y]; rw [if_pos (by omega)]
        obtain ⟨j1, j2⟩ := hi i.val (by omega)
        rw [this, if_neg (by omega)]
        refine ⟨by simp [tr, wrd], ?_⟩
        rw [j2, j1]; rfl
    have hJ : inJ b (cel b m).1 (cel b m).2 := cel_inJ hmM
    have := (colD_iff hJ).1 (sep _ _ (hsp m hmM.le) (hsp (m + 1) hmM) y L1 L2 (cel b m) hJ)
    rw [mem_pre, mem_pre, rk_cel] at this
    have := this.2 ⟨hJ, by omega⟩
    omega
  have hsum : (w - 1) * (2 * f + z + 1) ≤ B T := by
    refine le_trans ?_ (hlen' T (by omega) lo (by omega))
    have := sum_count_le ((Ico lo (lo + w - 1)).image (cel b)) (fun _ => 2 * f + z + 1) (P h) (fun v hv => by
      obtain ⟨m, hm, e⟩ := mem_image.1 hv
      rw [← e]; exact hcount m hm)
    rw [sum_const, card_image_of_injOn (fun m hm m' hm' e => inj m (by rw [mem_coe, mem_Ico] at hm; omega) m' (by rw [mem_coe, mem_Ico] at hm'; omega) e),
      Nat.card_Ico, smul_eq_mul] at this
    have e : lo + w - 1 - lo = w - 1 := by omega
    rwa [e] at this
  have hw : w ≤ 1 + B T / (2 * f + z + 1) := by
    have := (Nat.le_div_iff_mul_le (show 0 < 2 * f + z + 1 by omega)).2 hsum
    omega
  calc M + 1 ≤ w * ∏ i ∈ range T, (1 + B i) := a3
    _ ≤ (1 + B T / (2 * f + z + 1)) * ∏ i ∈ range T, (1 + B i) := Nat.mul_le_mul_right _ hw
    _ = _ := Nat.mul_comm _ _

def rp (r : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) := L.flatMap fun v => List.replicate r v
theorem rp_len (r : ℕ) (L : List (ℕ × ℕ)) : (rp r L).length = r * L.length := by
  induction L with
  | nil => rfl
  | cons v L ih => rw [rp, List.flatMap_cons, List.length_append, List.length_replicate, ← rp, ih, List.length_cons]; ring
theorem rp_mem {r : ℕ} {L : List (ℕ × ℕ)} {v : ℕ × ℕ} (h : v ∈ rp r L) : v ∈ L := by
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
  rw [(List.mem_replicate.1 h).2]; exact hw
theorem rp_count {r : ℕ} {L : List (ℕ × ℕ)} {v : ℕ × ℕ} (h : v ∈ L) : r ≤ (rp r L).count v := by
  induction L with
  | nil => simp at h
  | cons w L ih =>
    rw [rp, List.flatMap_cons, List.count_append, ← rp]
    by_cases e : v = w
    · subst e; rw [List.count_replicate_self]; omega
    · have := ih ((List.mem_cons.1 h).resolve_left e); omega

theorem noisy {f z : ℕ} {L : List (ℕ × ℕ)} {y : Yy} {c l : Cc} (hy : y.length = (rp (2 * f + z + 1) L).length)
    (hz : nonesN y ≤ z) (h1 : errsN (wrd c (rp (2 * f + z + 1) L)) y ≤ f) (h2 : errsN (wrd l (rp (2 * f + z + 1) L)) y ≤ f) :
    ∀ v ∈ L, c v.1 v.2 = l v.1 v.2 := by
  intro v hv
  by_contra hne
  have := count_le (fun v => c v.1 v.2) (fun v => l v.1 v.2) v hne (rp (2 * f + z + 1) L) y hy
  have h3 := rp_count (r := 2 * f + z + 1) hv
  unfold wrd at h1 h2
  omega

section Upper
variable (b R f z : ℕ) (cn : ℕ → ℕ)

def Wd : ℕ → ℕ
  | 0 => (b + 1) ^ 2 + 1
  | i + 1 => (Wd i + cn i) / (cn i + 1)

def lw (val : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => lw val i + Wd b cn (i + 1) * ((val - lw val i) / Wd b cn (i + 1))

def bs (i l1 l2 : ℕ) : List (ℕ × ℕ) :=
  (List.range (cn i)).flatMap fun j => bothS b (l1 + (j + 1) * Wd b cn (i + 1)) (l2 + (j + 1) * Wd b cn (i + 1))

theorem bs_len (i l1 l2 : ℕ) : (bs b cn i l1 l2).length ≤ 4 * cn i := by
  unfold bs
  generalize cn i = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    have : (bothS b (l1 + (n + 1) * Wd b cn (i + 1)) (l2 + (n + 1) * Wd b cn (i + 1))).length ≤ 4 := by
      unfold bothS
      rw [List.length_append, List.length_map]
      have a1 := sit_len b (l1 + (n + 1) * Wd b cn (i + 1))
      have a2 := sit_len b (l2 + (n + 1) * Wd b cn (i + 1))
      omega
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

theorem bothS_J {k1 k2 : ℕ} : ∀ v ∈ bothS b k1 k2, inJ b v.1 v.2 := by
  intro v hv
  rcases List.mem_append.1 hv with h | h
  · exact sit_J v h
  · obtain ⟨w, hw, e⟩ := List.mem_map.1 h
    rw [← e]; exact inJ_swp (sit_J w hw)

theorem bs_J {i l1 l2 : ℕ} : ∀ v ∈ bs b cn i l1 l2, inJ b v.1 v.2 := by
  intro v hv
  obtain ⟨j, _, h⟩ := List.mem_flatMap.1 hv
  exact bothS_J b v h

theorem Wd_pos (i : ℕ) : 0 < Wd b cn i := by
  induction i with
  | zero => simp [Wd]
  | succ i ih => rw [Wd]; exact Nat.div_pos (by omega) (by omega)

theorem Wd_mul (i : ℕ) : Wd b cn i ≤ Wd b cn (i + 1) * (cn i + 1) := by
  rw [Wd]
  have := Nat.div_add_mod (Wd b cn i + cn i) (cn i + 1)
  have h2 := Nat.mod_lt (Wd b cn i + cn i) (show 0 < cn i + 1 by omega)
  have e : (cn i + 1) * ((Wd b cn i + cn i) / (cn i + 1)) = (Wd b cn i + cn i) / (cn i + 1) * (cn i + 1) := Nat.mul_comm _ _
  omega

theorem lw_inv (val : ℕ) (hv : val ≤ (b + 1) ^ 2) (i : ℕ) : lw b cn val i ≤ val ∧ val < lw b cn val i + Wd b cn i := by
  induction i with
  | zero => simp [lw, Wd]; omega
  | succ i ih =>
    have hp := Wd_pos b cn (i + 1)
    have h1 := Nat.div_add_mod (val - lw b cn val i) (Wd b cn (i + 1))
    have h2 := Nat.mod_lt (val - lw b cn val i) hp
    rw [lw]; omega

theorem Wd_end (R : ℕ) (h : (b + 1) ^ 2 + 1 ≤ ∏ i ∈ range R, (1 + cn i)) : Wd b cn R ≤ 1 := by
  have key : ∀ i ≤ R, Wd b cn i ≤ ∏ j ∈ Ico i R, (1 + cn j) := by
    intro i
    induction i with
    | zero => intro _; rw [← range_eq_Ico]; exact h
    | succ i ih =>
      intro hi
      have a := ih (by omega)
      rw [prod_eq_prod_Ico_succ_bot (by omega)] at a
      rw [Wd]
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have : (cn i + 1) * ∏ j ∈ Ico (i + 1) R, (1 + cn j) = (1 + cn i) * ∏ j ∈ Ico (i + 1) R, (1 + cn j) := by rw [Nat.add_comm]
      omega
  simpa using key R le_rfl

theorem next_eq (i : ℕ) (v v' : ℕ) (hv : v ≤ (b + 1) ^ 2) (hv' : v' ≤ (b + 1) ^ 2) (hl : lw b cn v i = lw b cn v' i)
    (ht : ∀ j < cn i, (lw b cn v i + (j + 1) * Wd b cn (i + 1) ≤ v ↔ lw b cn v i + (j + 1) * Wd b cn (i + 1) ≤ v')) :
    lw b cn v (i + 1) = lw b cn v' (i + 1) := by
  have hp := Wd_pos b cn (i + 1)
  have hm := Wd_mul b cn i
  obtain ⟨a1, a2⟩ := lw_inv b cn v hv i
  obtain ⟨b1, b2⟩ := lw_inv b cn v' hv' i
  rw [lw, lw, ← hl]
  rw [← hl] at b1 b2
  congr 2
  have hj : ∀ u, lw b cn v i ≤ u → u < lw b cn v i + Wd b cn i → (u - lw b cn v i) / Wd b cn (i + 1) ≤ cn i := fun u h1 h2 => by
    rw [← Nat.lt_succ_iff]
    refine Nat.div_lt_of_lt_mul ?_
    rw [Nat.succ_eq_add_one]; omega
  have j1 := hj v a1 a2
  have j2 := hj v' b1 b2
  have bit : ∀ u, lw b cn v i ≤ u → ∀ j, (lw b cn v i + (j + 1) * Wd b cn (i + 1) ≤ u ↔ j + 1 ≤ (u - lw b cn v i) / Wd b cn (i + 1)) := fun u h1 j => by
    rw [Nat.le_div_iff_mul_le hp]; omega
  have ht' : ∀ j < cn i, (j + 1 ≤ (v - lw b cn v i) / Wd b cn (i + 1) ↔ j + 1 ≤ (v' - lw b cn v i) / Wd b cn (i + 1)) := fun j h => by
    rw [← bit v a1, ← bit v' b1]; exact ht j h
  generalize (v - lw b cn v i) / Wd b cn (i + 1) = x at *
  generalize (v' - lw b cn v i) / Wd b cn (i + 1) = x' at *
  by_contra hne
  rcases lt_or_gt_of_ne hne with g | g
  · have := (ht' (x' - 1) (by omega)).2 (by omega); omega
  · have := (ht' (x - 1) (by omega)).1 (by omega); omega

def bk (i : ℕ) (D : Finset (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if i + 1 = R then rp (2 * f + z + 1) (bs b cn i (lw b cn (rr b D) i) (lw b cn (rc b D) i))
  else bs b cn i (lw b cn (rr b D) i) (lw b cn (rc b D) i)

def HD (D : Finset (ℕ × ℕ)) : ℕ → List Yy
  | 0 => []
  | i + 1 => HD D i ++ [(wrd (colD b D) (bk b R f z cn i D)).map some]

theorem HD_len (D : Finset (ℕ × ℕ)) (i : ℕ) : (HD b R f z cn D i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [HD, ih]

def St (D D' : Finset (ℕ × ℕ)) (i : ℕ) : Prop := lw b cn (rr b D) i = lw b cn (rr b D') i ∧ lw b cn (rc b D) i = lw b cn (rc b D') i

theorem St_next {D D' : Finset (ℕ × ℕ)} (hD : IsDown b D) (hD' : IsDown b D') (i : ℕ) (h : St b cn D D' i)
    (ha : ∀ v ∈ bs b cn i (lw b cn (rr b D) i) (lw b cn (rc b D) i), colD b D v.1 v.2 = colD b D' v.1 v.2) : St b cn D D' (i + 1) := by
  have ha' : ∀ v ∈ bs b cn i (lw b cn (rr b D) i) (lw b cn (rc b D) i), (v ∈ D ↔ v ∈ D') := fun v hv => (colD_iff (bs_J b cn v hv)).1 (ha v hv)
  have hp := Wd_pos b cn (i + 1)
  refine ⟨next_eq b cn i _ _ (rr_le hD) (rr_le hD') h.1 fun j hj => ?_, next_eq b cn i _ _ (rc_le hD) (rc_le hD') h.2 fun j hj => ?_⟩
  · have hk : 0 < lw b cn (rr b D) i + (j + 1) * Wd b cn (i + 1) := by have := Nat.mul_pos (show 0 < j + 1 by omega) hp; omega
    rw [thr_iff hD hk, thr_iff hD' hk]
    refine exists_congr fun v => and_congr_right fun hv => ha' v ?_
    exact List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_append_left _ hv⟩
  · have hk : 0 < lw b cn (rc b D) i + (j + 1) * Wd b cn (i + 1) := by have := Nat.mul_pos (show 0 < j + 1 by omega) hp; omega
    rw [rc_eq b D']
    rw [show (lw b cn (rc b D) i + (j + 1) * Wd b cn (i + 1) ≤ rc b D) = (lw b cn (rc b D) i + (j + 1) * Wd b cn (i + 1) ≤ rr b (tD D)) by rw [rc_eq b D]]
    rw [thr_iff (tD_down hD) hk, thr_iff (tD_down hD') hk]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [mem_tD, mem_tD]
    exact ha' (swp v) (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_append_right _ (List.mem_map.2 ⟨v, hv, rfl⟩)⟩)

theorem wrd_eq {c l : Cc} {L : List (ℕ × ℕ)} (h : wrd c L = wrd l L) : ∀ v ∈ L, c v.1 v.2 = l v.1 v.2 := fun v hv =>
  List.map_inj_left.1 h v hv

theorem HD_St {D D' : Finset (ℕ × ℕ)} (hD : IsDown b D) (hD' : IsDown b D') (i : ℕ) (h : HD b R f z cn D i = HD b R f z cn D' i) : St b cn D D' i := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    have hs := ih h1
    have eb : bk b R f z cn i D = bk b R f z cn i D' := by unfold bk; rw [hs.1, hs.2]
    have h3 : (wrd (colD b D) (bk b R f z cn i D)).map some = (wrd (colD b D') (bk b R f z cn i D)).map some := by
      rw [← eb] at h2; simpa using h2
    have h4 := wrd_eq (List.map_injective_iff.2 (Option.some_injective _) h3)
    refine St_next b cn hD hD' i hs fun v hv => h4 v ?_
    unfold bk
    split_ifs
    · exact List.mem_flatMap.2 ⟨v, hv, List.mem_replicate.2 ⟨by omega, rfl⟩⟩
    · exact hv

open Classical in
noncomputable def Pq (h : List Yy) : List (ℕ × ℕ) :=
  if hx : ∃ D, SpD b D ∧ HD b R f z cn D h.length = h then bk b R f z cn h.length hx.choose else []

theorem bk_J (i : ℕ) (D : Finset (ℕ × ℕ)) : ∀ v ∈ bk b R f z cn i D, inJ b v.1 v.2 := by
  intro v hv
  unfold bk at hv
  split_ifs at hv
  · exact bs_J b cn v (rp_mem hv)
  · exact bs_J b cn v hv

theorem Pq_J (h : List Yy) : ∀ v ∈ Pq b R f z cn h, inJ b v.1 v.2 := by
  intro v hv
  unfold Pq at hv
  split_ifs at hv
  · exact bk_J b R f z cn _ _ v hv
  · simp at hv

theorem Pq_eq {D : Finset (ℕ × ℕ)} (hD : SpD b D) (i : ℕ) : Pq b R f z cn (HD b R f z cn D i) = bk b R f z cn i D := by
  have hx : ∃ D', SpD b D' ∧ HD b R f z cn D' (HD b R f z cn D i).length = HD b R f z cn D i := ⟨D, hD, by rw [HD_len]⟩
  unfold Pq
  rw [dif_pos hx]
  obtain ⟨h1, h2⟩ := hx.choose_spec
  generalize hx.choose = D' at h1 h2
  rw [HD_len] at h2 ⊢
  have := HD_St b R f z cn h1.down hD.down i h2
  unfold bk; rw [this.1, this.2]

theorem hist_HD {D : Finset (ℕ × ℕ)} (hD : SpD b D) (y : ℕ → Yy) (hy : Lg (Pq b R f z cn) R f z y (colD b D)) :
    ∀ i < R, hist y i = HD b R f z cn D i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have e := ih (by omega)
    have := (hy ⟨i, by omega⟩).2
    dsimp only at this
    rw [if_neg (by omega), e, Pq_eq b R f z cn hD] at this
    rw [hist_succ, e, this]; rfl

theorem upper_len {D : Finset (ℕ × ℕ)} (hD : SpD b D) (y : ℕ → Yy) (hy : Lg (Pq b R f z cn) R f z y (colD b D)) (i : ℕ) (hi : i < R) (Bi : ℕ)
    (hB : cn i = if i + 1 = R then Bi / (2 * f + z + 1) else Bi) : (Pq b R f z cn (hist y i)).length ≤ 4 * Bi := by
  rw [hist_HD b R f z cn hD y hy i hi, Pq_eq b R f z cn hD]
  have := bs_len b cn i (lw b cn (rr b D) i) (lw b cn (rc b D) i)
  unfold bk
  split_ifs with h
  · rw [if_pos h] at hB
    rw [rp_len]
    have h1 := Nat.mul_le_mul_left (2 * f + z + 1) this
    have h2 := Nat.mul_div_le Bi (2 * f + z + 1)
    rw [hB] at h1
    have e : (2 * f + z + 1) * (4 * (Bi / (2 * f + z + 1))) = 4 * ((2 * f + z + 1) * (Bi / (2 * f + z + 1))) := by ring
    omega
  · rw [if_neg h] at hB; omega

theorem upper_sep (hR : 0 < R) (hT : (b + 1) ^ 2 + 1 ≤ ∏ i ∈ range R, (1 + cn i)) {D D' : Finset (ℕ × ℕ)} (hD : SpD b D) (hD' : SpD b D') (y : ℕ → Yy)
    (h1 : Lg (Pq b R f z cn) R f z y (colD b D)) (h2 : Lg (Pq b R f z cn) R f z y (colD b D')) : D = D' := by
  obtain ⟨T, rfl⟩ : ∃ T, R = T + 1 := ⟨R - 1, by omega⟩
  have e1 := hist_HD b (T + 1) f z cn hD y h1 T (by omega)
  have e2 := hist_HD b (T + 1) f z cn hD' y h2 T (by omega)
  have hs := HD_St b (T + 1) f z cn hD.down hD'.down T (e1.symm.trans e2)
  have l1 := h1 ⟨T, by omega⟩
  have l2 := h2 ⟨T, by omega⟩
  dsimp only at l1 l2
  rw [if_pos rfl, e1, Pq_eq b (T + 1) f z cn hD] at l1 l2
  unfold bk at l1 l2
  rw [if_pos rfl] at l1 l2
  have ag := noisy l1.1 l1.2.1 l1.2.2 l2.2.2
  have hn := St_next b cn hD.down hD'.down T hs ag
  have hW := Wd_end b cn (T + 1) hT
  have fin : ∀ v v', v ≤ (b + 1) ^ 2 → v' ≤ (b + 1) ^ 2 → lw b cn v (T + 1) = lw b cn v' (T + 1) → v = v' := fun v v' hv hv' e => by
    have a := lw_inv b cn v hv (T + 1)
    have c := lw_inv b cn v' hv' (T + 1)
    omega
  have r1 := fin _ _ (rr_le hD.down) (rr_le hD'.down) hn.1
  have r2 := fin _ _ (rc_le hD.down) (rc_le hD'.down) hn.2
  exact Subset.antisymm (rank_eq hD.down hD'.down hD r1 r2) (rank_eq hD'.down hD.down hD' r1.symm r2.symm)

end Upper
end PEqualNP.Outside.L_lib_2747

namespace PEqualNP.Outside.L_lib_2747

theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

def Rp (b : ℕ) (c : Cc) (D : Finset (ℕ × ℕ)) : Prop := ∀ x y, inV b x y → c x y = colD b D x y

theorem wrd_rp {b : ℕ} {c : Cc} {D : Finset (ℕ × ℕ)} (h : Rp b c D) {L : List (ℕ × ℕ)} (hL : ∀ v ∈ L, inJ b v.1 v.2) :
    wrd c L = wrd (colD b D) L := by
  unfold wrd
  exact List.map_congr_left fun v hv => h v.1 v.2 (inJ_inV (hL v hv))

theorem Lg_rp {b R f z : ℕ} {c : Cc} {D : Finset (ℕ × ℕ)} (h : Rp b c D) {P : List Yy → List (ℕ × ℕ)} (hP : ∀ h, ∀ v ∈ P h, inJ b v.1 v.2)
    (y : ℕ → Yy) : Lg P R f z y c ↔ Lg P R f z y (colD b D) := by
  unfold Lg
  refine forall_congr' fun i => ?_
  rw [wrd_rp h (hP _)]

theorem rp_self (b : ℕ) (D : Finset (ℕ × ℕ)) : Rp b (colD b D) D := fun _ _ _ => rfl

theorem ne_iff {b : ℕ} {c : Cc} {D : Finset (ℕ × ℕ)} (h : Rp b c D) {v : ℕ × ℕ} (hv : inJ b v.1 v.2) :
    c v.1 v.2 ≠ ac b v.1 v.2 ↔ v ∈ D := by
  rw [h v.1 v.2 (inJ_inV hv), ← colD_empty b, ne_eq, colD_iff hv]
  simp

theorem main : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  ∃ a : C, proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
     let X := Nat × Nat
     let Y := List (Option (Fin 3))
     let hist := fun (y : Nat → Y) (i : Nat) => List.ofFn (fun j : Fin i => y j.val)
     (∀ c : C, fits c → wind c = wind a) ∧
     let box := fun (G : Finset (Nat × Nat)) => J.filter (fun v =>
       ∃ w ∈ G, v.1 ≤ w.1 ∧ v.2 ≤ w.2)
     let changed := fun (c : C) => J.filter (fun v => c v.1 v.2 ≠ a v.1 v.2)
     let sparse := fun (c : C) => fits c ∧ ∃ G : Finset (Nat × Nat),
       G ⊆ J ∧ G.card ≤ 2 ∧ changed c = box G
     (∀ G : Finset (Nat × Nat), G ⊆ J → G.card ≤ 2 →
       ∃ c : C, fits c ∧ changed c = box G) ∧
     (∀ c l : C, sparse c → sparse l → changed c = changed l → agree V c l) ∧
     ∀ R : Nat, 0 < R → ∀ f z : Nat,
       let legal := fun (P : List Y → List X) (y : Nat → Y) (c : C) =>
         ∀ i : Fin R,
           let bank := P (hist y i.val)
           let word := bank.map (fun v => c v.1 v.2)
           let reply := y i.val
           reply.length = bank.length ∧
           (if i.val+1 = R then
             (reply.filter (fun x => decide (x = none))).length ≤ z ∧
             ((reply.zip word).filter (fun e => decide (e.1 ≠ none ∧ e.1 ≠ some e.2))).length ≤ f
           else reply = word.map some)
       let works := fun (B : Fin R → Nat) => ∃ P : List Y → List X,
         (∀ h, ∀ v ∈ P h, v ∈ J) ∧
         (∀ (c : C) (y : Nat → Y), sparse c → legal P y c →
           ∀ i : Fin R, (P (hist y i.val)).length ≤ B i) ∧
         ∀ (c l : C) (y : Nat → Y), sparse c → sparse l →
           legal P y c → legal P y l → agree V c l
       let rho := 2*f+z+1
       ∀ B : Fin R → Nat,
         let test := n^2+1 ≤ ∏ i : Fin R, (1+(if i.val+1=R then B i / rho else B i))
         (works B → test) ∧ (test → works (fun i => 4*B i)) ∧
         (R=1 → (works B ↔ ∀ i : Fin R, rho*n^2 ≤ B i)))) := by
  intro b hb
  refine ⟨ac b, T_proper b, T_affine b, ?_⟩
  intro fits X Y hist0
  refine ⟨T_wind b, ?_⟩
  intro box0 changed sparse
  have hfits : ∀ f, fits f ↔ fitsP b f := fun f => fitsS_iff b f
  have hch : ∀ c v, v ∈ changed c ↔ inJ b v.1 v.2 ∧ c v.1 v.2 ≠ ac b v.1 v.2 := fun c v => by
    refine Iff.trans mem_filter_g ?_
    exact and_congr (mem_Js b v) Iff.rfl
  have hbx : ∀ G v, v ∈ box0 G ↔ v ∈ box b G := fun G v => by
    rw [mem_box]
    refine Iff.trans mem_filter_g ?_
    exact and_congr (mem_Js b v) Iff.rfl
  have chD : ∀ c D, Rp b c D → IsDown b D → ∀ v, v ∈ changed c ↔ v ∈ D := fun c D hr hD v => by
    rw [hch]
    constructor
    · rintro ⟨h1, h2⟩; exact (ne_iff hr h1).1 h2
    · intro h; exact ⟨(hD v h).1, (ne_iff hr (hD v h).1).2 h⟩
  have hsp : ∀ c, sparse c → ∃ D, SpD b D ∧ Rp b c D := by
    rintro c ⟨hf, G, hGJ, hG, he⟩
    obtain ⟨D, hD, hr⟩ := fits_struct b c ((hfits c).1 hf)
    refine ⟨D, ⟨G, hG, fun v hv => (mem_Js b v).1 (hGJ hv), ?_⟩, hr⟩
    ext v
    rw [← chD c D hr hD v, he]; exact hbx G v
  have mk : ∀ D, SpD b D → sparse (colD b D) := by
    rintro D hD
    have hdn := hD.down
    obtain ⟨G, h1, h2, h3⟩ := hD
    refine ⟨(hfits _).2 (fits_colD b D hdn), G, fun v hv => (mem_Js b v).2 (h2 v hv), h1, ?_⟩
    ext v
    rw [chD _ D (rp_self b D) hdn v, hbx, h3]
  have hagree : ∀ c l : Cc, (∀ x y, inV b x y → c x y = l x y) → ∀ v ∈ Vs b, c v.1 v.2 = l v.1 v.2 := fun c l h v hv =>
    h v.1 v.2 ((mem_Vs b v).1 hv)
  refine ⟨?_, ?_, ?_⟩
  · intro G hGJ hG
    have hD : SpD b (box b G) := ⟨G, hG, fun v hv => (mem_Js b v).1 (hGJ hv), rfl⟩
    refine ⟨colD b (box b G), (hfits _).2 (fits_colD b _ hD.down), ?_⟩
    ext v
    rw [chD _ _ (rp_self b _) hD.down v, hbx]
  · intro c l hc hl he
    obtain ⟨D, hD, hr⟩ := hsp c hc
    obtain ⟨D', hD', hr'⟩ := hsp l hl
    have : D = D' := by
      ext v
      rw [← chD c D hr hD.down v, ← chD l D' hr' hD'.down v, he]
    subst this
    exact hagree c l fun x y h => (hr x y h).trans (hr' x y h).symm
  · intro R hR f z legal works rho B test
    have hleg : ∀ P y c, legal P y c ↔ Lg P R f z y c := by
      intro P y c
      refine forall_congr' fun i => and_congr Iff.rfl ?_
      by_cases h : i.val + 1 = R
      · rw [if_pos h, if_pos h]; exact Iff.rfl
      · rw [if_neg h, if_neg h]; exact Iff.rfl
    let Bn : ℕ → ℕ := fun i => if h : i < R then B ⟨i, h⟩ else 0
    let cn : ℕ → ℕ := fun i => if i + 1 = R then Bn i / (2 * f + z + 1) else Bn i
    have hprod : (∏ i : Fin R, (1 + (@ite ℕ (i.val + 1 = R) (Classical.propDecidable _) (B i / rho) (B i)))) = ∏ i ∈ Finset.range R, (1 + cn i) := by
      rw [← Fin.prod_univ_eq_prod_range (fun i => 1 + cn i) R]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [cn, Bn]
      rw [dif_pos i.isLt]
      by_cases h : i.val + 1 = R
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
    have htest : test ↔ (b + 1) ^ 2 + 1 ≤ ∏ i ∈ Finset.range R, (1 + cn i) := by
      rw [← hprod]
    have sepD : ∀ D D', (∀ v ∈ Vs b, colD b D v.1 v.2 = colD b D' v.1 v.2) → ∀ v : ℕ × ℕ, inJ b v.1 v.2 → colD b D v.1 v.2 = colD b D' v.1 v.2 :=
      fun D D' h v hv => h v ((mem_Vs b v).2 (inJ_inV hv))
    have low : works B → test := by
      rintro ⟨P, h1, h2, h3⟩
      rw [htest]
      obtain ⟨T, rfl⟩ : ∃ T, R = T + 1 := ⟨R - 1, by omega⟩
      have hPJ : ∀ h, ∀ v ∈ P h, inJ b v.1 v.2 := fun h v hv => (mem_Js b v).1 (h1 h v hv)
      have := lower b T f z Bn P hPJ (fun D hD y hy i hi => by
          have := h2 (colD b D) y (mk D hD) ((hleg P y _).2 hy) ⟨i, hi⟩
          dsimp only [Bn]; rw [dif_pos hi]; exact this)
        (fun D D' hD hD' y hy hy' => sepD D D' (h3 _ _ y (mk D hD) (mk D' hD') ((hleg P y _).2 hy) ((hleg P y _).2 hy')))
      rw [Finset.prod_range_succ]
      have e1 : ∏ i ∈ Finset.range T, (1 + cn i) = ∏ i ∈ Finset.range T, (1 + Bn i) :=
        Finset.prod_congr rfl fun i hi => by
          rw [Finset.mem_range] at hi
          dsimp only [cn]; rw [if_neg (by omega)]
      rw [e1]
      dsimp only [cn]; rw [if_pos rfl]; exact this
    refine ⟨low, fun ht => ?_, fun hR1 => ⟨fun hw i => ?_, fun hB => ?_⟩⟩
    · rw [htest] at ht
      refine ⟨Pq b R f z cn, fun h v hv => (mem_Js b v).2 (Pq_J b R f z cn h v hv), fun c y hc hy i => ?_, fun c l y hc hl hy hy' => ?_⟩
      · obtain ⟨D, hD, hr⟩ := hsp c hc
        have hy2 := (Lg_rp hr (Pq_J b R f z cn) y).1 ((hleg _ y c).1 hy)
        refine upper_len b R f z cn hD y hy2 i.val i.isLt (B i) ?_
        dsimp only [cn, Bn]; rw [dif_pos i.isLt]
      · obtain ⟨D, hD, hr⟩ := hsp c hc
        obtain ⟨D', hD', hr'⟩ := hsp l hl
        have hy2 := (Lg_rp hr (Pq_J b R f z cn) y).1 ((hleg _ y c).1 hy)
        have hy3 := (Lg_rp hr' (Pq_J b R f z cn) y).1 ((hleg _ y l).1 hy')
        have := upper_sep b R f z cn hR ht hD hD' y hy2 hy3
        subst this
        exact hagree c l fun x y h => (hr x y h).trans (hr' x y h).symm
    · have ht := htest.1 (low hw)
      subst hR1
      rw [Finset.prod_range_one] at ht
      dsimp only [cn, Bn] at ht
      rw [if_pos rfl, dif_pos (by omega)] at ht
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
      rw [hi]
      have h2 : (b + 1) ^ 2 ≤ B ⟨0, by omega⟩ / (2 * f + z + 1) := by omega
      have := (Nat.le_div_iff_mul_le (show 0 < 2 * f + z + 1 by omega)).1 h2
      rw [Nat.mul_comm] at this
      exact this
    · subst hR1
      refine ⟨fun _ => rp (2 * f + z + 1) (Jf b).toList, fun h v hv => ?_, fun c y hc hy i => ?_, fun c l y hc hl hy hy' => ?_⟩
      · exact (mem_Js b v).2 ((mem_Jf b v).1 (Finset.mem_toList.1 (rp_mem hv)))
      · have e : (Jf b).toList.length = (b + 1) ^ 2 := by
          rw [Finset.length_toList]
          unfold Jf
          rw [Finset.card_product, Nat.card_Icc, pow_two]
          have : 2 * b + 3 + 1 - (b + 3) = b + 1 := by omega
          rw [this]
        have := hB i
        change (rp (2 * f + z + 1) (Jf b).toList).length ≤ B i
        rw [rp_len, e]; exact this
      · obtain ⟨D, hD, hr⟩ := hsp c hc
        obtain ⟨D', hD', hr'⟩ := hsp l hl
        have k1 := (hleg (fun _ => rp (2 * f + z + 1) (Jf b).toList) y c).1 hy ⟨0, by omega⟩
        have k2 := (hleg (fun _ => rp (2 * f + z + 1) (Jf b).toList) y l).1 hy' ⟨0, by omega⟩
        dsimp only at k1 k2
        rw [if_pos (show 0 + 1 = 1 from rfl)] at k1 k2
        have ag := noisy k1.1 k1.2.1 k1.2.2 k2.2.2
        have : D = D' := by
          ext v
          rw [← chD c D hr hD.down v, ← chD l D' hr' hD'.down v, hch, hch]
          refine and_congr_right fun hv => ?_
          rw [ag v (Finset.mem_toList.2 ((mem_Jf b v).2 hv))]
        subst this
        exact hagree c l fun x y h => (hr x y h).trans (hr' x y h).symm

end PEqualNP.Outside.L_lib_2747

theorem PEqualNP.Outside.L_lib_2747 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  ∃ a : C, proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
     let X := Nat × Nat
     let Y := List (Option (Fin 3))
     let hist := fun (y : Nat → Y) (i : Nat) => List.ofFn (fun j : Fin i => y j.val)
     (∀ c : C, fits c → wind c = wind a) ∧
     let box := fun (G : Finset (Nat × Nat)) => J.filter (fun v =>
       ∃ w ∈ G, v.1 ≤ w.1 ∧ v.2 ≤ w.2)
     let changed := fun (c : C) => J.filter (fun v => c v.1 v.2 ≠ a v.1 v.2)
     let sparse := fun (c : C) => fits c ∧ ∃ G : Finset (Nat × Nat),
       G ⊆ J ∧ G.card ≤ 2 ∧ changed c = box G
     (∀ G : Finset (Nat × Nat), G ⊆ J → G.card ≤ 2 →
       ∃ c : C, fits c ∧ changed c = box G) ∧
     (∀ c l : C, sparse c → sparse l → changed c = changed l → agree V c l) ∧
     ∀ R : Nat, 0 < R → ∀ f z : Nat,
       let legal := fun (P : List Y → List X) (y : Nat → Y) (c : C) =>
         ∀ i : Fin R,
           let bank := P (hist y i.val)
           let word := bank.map (fun v => c v.1 v.2)
           let reply := y i.val
           reply.length = bank.length ∧
           (if i.val+1 = R then
             (reply.filter (fun x => decide (x = none))).length ≤ z ∧
             ((reply.zip word).filter (fun e => decide (e.1 ≠ none ∧ e.1 ≠ some e.2))).length ≤ f
           else reply = word.map some)
       let works := fun (B : Fin R → Nat) => ∃ P : List Y → List X,
         (∀ h, ∀ v ∈ P h, v ∈ J) ∧
         (∀ (c : C) (y : Nat → Y), sparse c → legal P y c →
           ∀ i : Fin R, (P (hist y i.val)).length ≤ B i) ∧
         ∀ (c l : C) (y : Nat → Y), sparse c → sparse l →
           legal P y c → legal P y l → agree V c l
       let rho := 2*f+z+1
       ∀ B : Fin R → Nat,
         let test := n^2+1 ≤ ∏ i : Fin R, (1+(if i.val+1=R then B i / rho else B i))
         (works B → test) ∧ (test → works (fun i => 4*B i)) ∧
         (R=1 → (works B ↔ ∀ i : Fin R, rho*n^2 ≤ B i)))) := by
  exact PEqualNP.Outside.L_lib_2747.main
