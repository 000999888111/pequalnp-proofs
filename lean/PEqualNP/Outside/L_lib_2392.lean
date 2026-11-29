import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2392

private def col3 (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩

private theorem col3_val (k : ℕ) : (col3 k).val = k % 3 := rfl

private theorem col3_eq_iff (k l : ℕ) : col3 k = col3 l ↔ k % 3 = l % 3 := by
  constructor
  · intro h
    have := congrArg Fin.val h
    simpa only [col3_val] using this
  · intro h
    apply Fin.ext
    simpa only [col3_val] using h

private def inV (b x y : ℕ) : Prop := x ≤ 3*b+6 ∧ y ≤ 3*b+6 ∧
  ((x ≤ b ∨ (b+3 ≤ x ∧ x ≤ 2*b+3) ∨ 2*b+6 ≤ x) ∨ (y ≤ b ∨ (b+3 ≤ y ∧ y ≤ 2*b+3) ∨ 2*b+6 ≤ y))

private def inJ (b x y : ℕ) : Prop := b+3 ≤ x ∧ x ≤ 2*b+3 ∧ b+3 ≤ y ∧ y ≤ 2*b+3

private theorem inJ_inV {b x y : ℕ} (h : inJ b x y) : inV b x y := by
  unfold inJ at h; unfold inV; omega

private def acv (b x y : ℕ) : ℕ :=
  if b+1 ≤ x ∧ x ≤ b+2 ∧ b+3 ≤ y ∧ y ≤ 2*b+3 then y + 2*x + 2*b
  else if b+1 ≤ y ∧ y ≤ b+2 ∧ b+3 ≤ x ∧ x ≤ 2*b+3 then x + 2*y + 2*b
  else x + y

private def ac (b x y : ℕ) : Fin 3 := col3 (acv b x y)

private def cv (b : ℕ) (D : Finset (ℕ × ℕ)) (x y : ℕ) : ℕ := if (x,y) ∈ D then x+y+2 else acv b x y

private def colD (b : ℕ) (D : Finset (ℕ × ℕ)) (x y : ℕ) : Fin 3 := col3 (cv b D x y)

private def Jf (b : ℕ) : Finset (ℕ × ℕ) := Finset.Icc (b+3) (2*b+3) ×ˢ Finset.Icc (b+3) (2*b+3)

private def fc (b : ℕ) : ℕ → ℕ → Fin 3 := colD b (Jf b)

private theorem mem_Jf (b : ℕ) (c : ℕ × ℕ) : c ∈ Jf b ↔ inJ b c.1 c.2 := by
  unfold Jf inJ
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

private def properP (b : ℕ) (f : ℕ → ℕ → Fin 3) : Prop := ∀ x y, inV b x y →
  (inV b (x+1) y → f x y ≠ f (x+1) y) ∧ (inV b x (y+1) → f x y ≠ f x (y+1))

private def fitsP (b : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  properP b f ∧ ∀ x y, inV b x y → ¬ inJ b x y → f x y = ac b x y

private def IsDown (b : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ c ∈ D, inJ b c.1 c.2 ∧ ∀ x y, inJ b x y → x ≤ c.1 → y ≤ c.2 → (x,y) ∈ D

private theorem acv_J {b x y : ℕ} (h : inJ b x y) : acv b x y = x + y := by
  unfold inJ at h; unfold acv; split_ifs <;> omega

private theorem ac_J {b x y : ℕ} (h : inJ b x y) : ac b x y = col3 (x+y) := by
  unfold ac; rw [acv_J h]

private theorem colD_in {b : ℕ} {D : Finset (ℕ × ℕ)} {x y : ℕ} (h : (x,y) ∈ D) :
    colD b D x y = col3 (x+y+2) := by
  unfold colD cv; rw [if_pos h]

private theorem colD_out {b : ℕ} {D : Finset (ℕ × ℕ)} {x y : ℕ} (h : (x,y) ∉ D) :
    colD b D x y = ac b x y := by
  unfold colD cv ac; rw [if_neg h]

private theorem col3_ne2 (k : ℕ) : col3 (k+2) ≠ col3 k := by
  rw [Ne, col3_eq_iff]; omega

private theorem fc_J {b x y : ℕ} (h : inJ b x y) : fc b x y = col3 (x+y+2) :=
  colD_in ((mem_Jf b (x,y)).2 h)

private theorem isDown_Jf (b : ℕ) : IsDown b (Jf b) := by
  intro c hc
  exact ⟨(mem_Jf b c).1 hc, fun x y h _ _ => (mem_Jf b (x,y)).2 h⟩

private theorem proper_colD (b : ℕ) (D : Finset (ℕ × ℕ)) (hD : IsDown b D) : properP b (colD b D) := by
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

private theorem fits_colD (b : ℕ) (D : Finset (ℕ × ℕ)) (hD : IsDown b D) : fitsP b (colD b D) := by
  refine ⟨proper_colD b D hD, ?_⟩
  intro x y _ hnj
  exact colD_out (fun h => hnj (hD _ h).1)

private theorem colD_empty (b : ℕ) : colD b ∅ = ac b := by
  funext x y
  exact colD_out (by simp)

private theorem isDown_empty (b : ℕ) : IsDown b ∅ := by
  intro c hc; simp at hc

private theorem band_iff (b x : ℕ) (hx : x ≤ 2*(b+3)+b) :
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

private noncomputable def Vs (b : ℕ) : Finset (ℕ × ℕ) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.range (2*(b+3)+b+1)) ×ˢ (Finset.range (2*(b+3)+b+1))).filter
    (fun v => v.1 % (b+3) ≤ b ∨ v.2 % (b+3) ≤ b)

private noncomputable def Js (b : ℕ) : Finset (ℕ × ℕ) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Vs b).filter (fun v => v.1 % (b+3) ≤ b ∧ v.2 % (b+3) ≤ b ∧
    ¬ (v.1 ≤ b ∨ 2*(b+3) ≤ v.1) ∧ ¬ (v.2 ≤ b ∨ 2*(b+3) ≤ v.2))

private theorem mem_Vs (b : ℕ) (v : ℕ × ℕ) : v ∈ Vs b ↔ inV b v.1 v.2 := by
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

private theorem mem_Js (b : ℕ) (v : ℕ × ℕ) : v ∈ Js b ↔ inJ b v.1 v.2 := by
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

private theorem mem_sdiff_g {α : Type} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ s \ t ↔ a ∈ s ∧ a ∉ t := Finset.mem_sdiff

private noncomputable def properS (b : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  ∀ v ∈ Vs b,
    ((v.1+1,v.2) ∈ Vs b → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ Vs b → f v.1 v.2 ≠ f v.1 (v.2+1))

private def agreeS (U : Finset (ℕ × ℕ)) (f g : ℕ → ℕ → Fin 3) : Prop := ∀ v ∈ U, f v.1 v.2 = g v.1 v.2

private noncomputable def fitsS (b : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  properS b f ∧ agreeS (Vs b \ Js b) f (ac b)

private theorem properS_iff (b : ℕ) (f : ℕ → ℕ → Fin 3) : properS b f ↔ properP b f := by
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

private theorem fitsS_iff (b : ℕ) (f : ℕ → ℕ → Fin 3) : fitsS b f ↔ fitsP b f := by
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

private theorem agreeV_iff (b : ℕ) (f g : ℕ → ℕ → Fin 3) :
    agreeS (Vs b) f g ↔ ∀ x y, inV b x y → f x y = g x y := by
  unfold agreeS
  constructor
  · intro h x y hv
    exact h (x,y) ((mem_Vs b _).2 hv)
  · intro h v hv
    exact h v.1 v.2 ((mem_Vs b _).1 hv)

private theorem T_proper (b : ℕ) : properS b (ac b) := by
  rw [properS_iff, ← colD_empty]
  exact proper_colD b ∅ (isDown_empty b)

private theorem T_affine (b : ℕ) : ∀ v ∈ Vs b,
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

private theorem T_full (b : ℕ) : fitsS b (fc b) := by
  rw [fitsS_iff]
  exact fits_colD b _ (isDown_Jf b)

private theorem T_ne (b : ℕ) : ∀ v ∈ Js b, ac b v.1 v.2 ≠ fc b v.1 v.2 := by
  intro v hv
  rw [mem_Js] at hv
  rw [ac_J hv, fc_J hv]
  exact (col3_ne2 _).symm

private theorem fits_struct (b : ℕ) (f : ℕ → ℕ → Fin 3) (hf : fitsP b f) :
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

private noncomputable def stpS (a c : Fin 3) : ℤ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if (a.val+1) % 3 = c.val then (1 : Int) else -1

private noncomputable def windS (b : ℕ) (f : ℕ → ℕ → Fin 3) : Fin 2 × Fin 2 → ℤ := fun a =>
  let x := a.1.val*(b+3)+b
  let y := a.2.val*(b+3)+b
  (∑ i ∈ Finset.range 3, (stpS (f (x+i) y) (f (x+i+1) y) + stpS (f (x+3) (y+i)) (f (x+3) (y+i+1)) -
    stpS (f (x+i) (y+3)) (f (x+i+1) (y+3)) - stpS (f x (y+i)) (f x (y+i+1)))) / 6

private noncomputable def loop (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  stpS (f x y) (f (x+1) y) + stpS (f (x+3) y) (f (x+3) (y+1)) -
    stpS (f x (y+3)) (f (x+1) (y+3)) - stpS (f x y) (f x (y+1))
  + (stpS (f (x+1) y) (f (x+2) y) + stpS (f (x+3) (y+1)) (f (x+3) (y+2)) -
    stpS (f (x+1) (y+3)) (f (x+2) (y+3)) - stpS (f x (y+1)) (f x (y+2)))
  + (stpS (f (x+2) y) (f (x+3) y) + stpS (f (x+3) (y+2)) (f (x+3) (y+3)) -
    stpS (f (x+2) (y+3)) (f (x+3) (y+3)) - stpS (f x (y+2)) (f x (y+3)))

private theorem wsum (f : ℕ → ℕ → Fin 3) (x y : ℕ) :
    (∑ i ∈ Finset.range 3, (stpS (f (x+i) y) (f (x+i+1) y) + stpS (f (x+3) (y+i)) (f (x+3) (y+i+1)) -
    stpS (f (x+i) (y+3)) (f (x+i+1) (y+3)) - stpS (f x (y+i)) (f x (y+i+1)))) = loop f x y := by
  unfold loop
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

private theorem stp_anti (c m : Fin 3) (h : c ≠ m) : stpS c m + stpS m c = 0 := by
  have h' : c.val ≠ m.val := fun e => h (Fin.ext e)
  have := c.isLt
  have := m.isLt
  unfold stpS
  split_ifs <;> omega

private theorem loop00 (b : ℕ) (f : ℕ → ℕ → Fin 3) (hf : fitsP b f) : loop f b b = loop (ac b) b b := by
  have hfa := hf.2
  unfold loop
  simp (disch := first | (unfold inV; omega) | (unfold inJ; omega)) only [hfa]
  have k : ac b (b+3) (b+2) = ac b (b+2) (b+3) := by
    unfold ac; rw [col3_eq_iff]; unfold acv; split_ifs <;> omega
  rw [k]; ring

private theorem loop11 (b : ℕ) (f : ℕ → ℕ → Fin 3) (hf : fitsP b f) :
    loop f (2*b+3) (2*b+3) = loop (ac b) (2*b+3) (2*b+3) := by
  have hfa := hf.2
  unfold loop
  simp (disch := first | (unfold inV; omega) | (unfold inJ; omega)) only [hfa]
  have k : ac b (2*b+3+1) (2*b+3) = ac b (2*b+3) (2*b+3+1) := by
    unfold ac; rw [col3_eq_iff]; unfold acv; split_ifs <;> omega
  rw [k]; ring

private theorem loop10 (b : ℕ) (f : ℕ → ℕ → Fin 3) (hf : fitsP b f) :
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

private theorem loop01 (b : ℕ) (f : ℕ → ℕ → Fin 3) (hf : fitsP b f) :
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

private theorem T_wind (b : ℕ) : ∀ f : ℕ → ℕ → Fin 3, fitsS b f → windS b f = windS b (ac b) := by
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

private noncomputable def nonesN (y : List (Option (Fin 3))) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (y.filter (fun w => decide (w = none))).length

private noncomputable def errsN (word : List (Fin 3)) (y : List (Option (Fin 3))) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((y.zip word).filter (fun w => decide (w.1 ≠ none ∧ w.1 ≠ some w.2))).length

private theorem nonesN_nil : nonesN [] = 0 := by simp [nonesN]

private theorem nonesN_none (y : List (Option (Fin 3))) : nonesN (none :: y) = nonesN y + 1 := by
  simp [nonesN, List.filter_cons]

private theorem nonesN_some (k : Fin 3) (y : List (Option (Fin 3))) : nonesN (some k :: y) = nonesN y := by
  simp [nonesN, List.filter_cons]

private theorem errsN_nil (word : List (Fin 3)) : errsN word [] = 0 := by simp [errsN]

private theorem errsN_none (k : Fin 3) (word : List (Fin 3)) (y : List (Option (Fin 3))) :
    errsN (k :: word) (none :: y) = errsN word y := by
  simp [errsN, List.filter_cons]

private theorem errsN_some (k k' : Fin 3) (word : List (Fin 3)) (y : List (Option (Fin 3))) :
    errsN (k :: word) (some k' :: y) = errsN word y + (if k' = k then 0 else 1) := by
  by_cases h : k' = k
  · simp [errsN, List.filter_cons, h]
  · simp [errsN, List.filter_cons, h]

private theorem count_le (F G : ℕ × ℕ → Fin 3) (c : ℕ × ℕ) (hc : F c ≠ G c) :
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

private def mk (F G : ℕ × ℕ → Fin 3) (c : ℕ × ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List (Option (Fin 3))
  | [], _, _ => []
  | w :: B, e1, e2 =>
    if w = c then
      (if 0 < e1 then none :: mk F G c B (e1-1) e2
       else if 0 < e2 then some (G c) :: mk F G c B e1 (e2-1)
       else some (F c) :: mk F G c B e1 e2)
    else some (F w) :: mk F G c B e1 e2

private theorem mk_spec (F G : ℕ × ℕ → Fin 3) (c : ℕ × ℕ) :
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

private theorem sum_count_le (Fr : Finset (ℕ × ℕ)) (m : ℕ × ℕ → ℕ) (B : List (ℕ × ℕ))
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

private noncomputable def spentS (b : ℕ) (f : ℕ → ℕ → Fin 3) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (if f (b+3) (b+3) = ac b (b+3) (b+3) then 0 else 1) +
    (if f (b+3+b) (b+3+b) = fc b (b+3+b) (b+3+b) then 0 else 1)

private noncomputable def legalS (b t z : ℕ) (bank : List (ℕ × ℕ)) (f : ℕ → ℕ → Fin 3)
    (y : List (Option (Fin 3))) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  y.length = bank.length ∧
    (y.filter (fun w => decide (w = none))).length ≤ z ∧
    spentS b f + ((y.zip (bank.map (fun w => f w.1 w.2))).filter
      (fun w => decide (w.1 ≠ none ∧ w.1 ≠ some w.2))).length ≤ t

private def obsP (u : ℕ × ℕ) (v : Fin 3 → ℕ × ℕ) (f : ℕ → ℕ → Fin 3) : Fin 3 × Fin 3 :=
  (f u.1 u.2, f (v (f u.1 u.2)).1 (v (f u.1 u.2)).2)

private noncomputable def worksS (b t z q : ℕ) : Prop :=
  ∃ u ∈ Js b, ∃ v : Fin 3 → ℕ × ℕ, (∀ k, v k ∈ Js b ∧ v k ≠ u) ∧
    ∃ P : Fin 3 × Fin 3 → List (ℕ × ℕ),
      (∀ o, ∀ w ∈ P o, w ∈ Js b) ∧
      ((∀ f : ℕ → ℕ → Fin 3, fitsS b f → 2 + (P (obsP u v f)).length ≤ q) ∧
       ∀ (f g : ℕ → ℕ → Fin 3) (y : List (Option (Fin 3))), fitsS b f → fitsS b g →
         obsP u v f = obsP u v g →
         legalS b t z (P (obsP u v f)) f y → legalS b t z (P (obsP u v g)) g y →
         agreeS (Vs b) f g)

private theorem legalS_iff (b t z : ℕ) (bank : List (ℕ × ℕ)) (f : ℕ → ℕ → Fin 3)
    (y : List (Option (Fin 3))) : legalS b t z bank f y ↔
      (y.length = bank.length ∧ nonesN y ≤ z ∧
        spentS b f + errsN (bank.map (fun w => f w.1 w.2)) y ≤ t) := Iff.rfl

private theorem spent_D (b : ℕ) (f : ℕ → ℕ → Fin 3) (D : Finset (ℕ × ℕ))
    (hfD : ∀ x y, inV b x y → f x y = colD b D x y) :
    spentS b f = (if (b+3,b+3) ∈ D then 1 else 0) + (if (2*b+3,2*b+3) ∈ D then 0 else 1) := by
  have e : b+3+b = 2*b+3 := by omega
  have hb : inJ b (b+3) (b+3) := by unfold inJ; omega
  have ht : inJ b (2*b+3) (2*b+3) := by unfold inJ; omega
  have e1 : (f (b+3) (b+3) = ac b (b+3) (b+3)) ↔ (b+3,b+3) ∉ D := by
    rw [hfD _ _ (inJ_inV hb), ac_J hb]
    constructor
    · intro h hm
      rw [colD_in hm] at h
      exact col3_ne2 _ h
    · intro hm
      rw [colD_out hm, ac_J hb]
  have e2 : (f (2*b+3) (2*b+3) = fc b (2*b+3) (2*b+3)) ↔ (2*b+3,2*b+3) ∈ D := by
    rw [hfD _ _ (inJ_inV ht), fc_J ht]
    constructor
    · intro h
      by_contra hm
      rw [colD_out hm, ac_J ht] at h
      exact col3_ne2 _ h.symm
    · intro hm
      rw [colD_in hm]
  unfold spentS
  rw [e]
  by_cases h1 : (b+3,b+3) ∈ D <;> by_cases h2 : (2*b+3,2*b+3) ∈ D
  · rw [if_neg (fun h => (e1.1 h) h1), if_pos (e2.2 h2), if_pos h1, if_pos h2]
  · rw [if_neg (fun h => (e1.1 h) h1), if_neg (fun h => h2 (e2.1 h)), if_pos h1, if_neg h2]
  · rw [if_pos (e1.2 h1), if_pos (e2.2 h2), if_neg h1, if_pos h2]
  · rw [if_pos (e1.2 h1), if_neg (fun h => h2 (e2.1 h)), if_neg h1, if_neg h2]

private theorem colD_congr (b : ℕ) (D D' : Finset (ℕ × ℕ)) (x y : ℕ) (h : (x,y) ∈ D ↔ (x,y) ∈ D') :
    colD b D x y = colD b D' x y := by
  by_cases hm : (x,y) ∈ D
  · rw [colD_in hm, colD_in (h.1 hm)]
  · rw [colD_out hm, colD_out (fun h' => hm (h.2 h'))]

private theorem need_count (b t z : ℕ) (ht : 2 ≤ t) (u : ℕ × ℕ) (v : Fin 3 → ℕ × ℕ)
    (P : Fin 3 × Fin 3 → List (ℕ × ℕ))
    (Hdec : ∀ (f g : ℕ → ℕ → Fin 3) (y : List (Option (Fin 3))), fitsP b f → fitsP b g →
         obsP u v f = obsP u v g →
         legalS b t z (P (obsP u v f)) f y → legalS b t z (P (obsP u v g)) g y →
         ∀ x y', inV b x y' → f x y' = g x y')
    (D0 D1 : Finset (ℕ × ℕ)) (h0 : IsDown b D0) (h1 : IsDown b D1) (c : ℕ × ℕ)
    (hcJ : inJ b c.1 c.2) (hc0 : c ∉ D0) (hc1 : c ∈ D1)
    (hoff : ∀ w, w ≠ c → (w ∈ D0 ↔ w ∈ D1))
    (hobs : obsP u v (colD b D0) = obsP u v (colD b D1)) :
    2*t + z + 1 ≤ (P (obsP u v (colD b D0))).count c + spentS b (colD b D0) +
      spentS b (colD b D1) := by
  by_contra hlt
  have s0 := spent_D b (colD b D0) D0 (fun _ _ _ => rfl)
  have s1 := spent_D b (colD b D1) D1 (fun _ _ _ => rfl)
  have s0le : spentS b (colD b D0) ≤ 2 := by rw [s0]; split_ifs <;> omega
  have s1le : spentS b (colD b D1) ≤ 2 := by rw [s1]; split_ifs <;> omega
  have hFG : ∀ w ∈ P (obsP u v (colD b D0)), w ≠ c →
      (fun w : ℕ × ℕ => colD b D0 w.1 w.2) w = (fun w : ℕ × ℕ => colD b D1 w.1 w.2) w := by
    intro w _ hw
    exact colD_congr b D0 D1 w.1 w.2 (hoff w hw)
  obtain ⟨i1, i2, i3, i4⟩ := mk_spec (fun w : ℕ × ℕ => colD b D0 w.1 w.2)
    (fun w : ℕ × ℕ => colD b D1 w.1 w.2) c (P (obsP u v (colD b D0))) z
    (t - spentS b (colD b D0)) hFG
  have key := Hdec (colD b D0) (colD b D1)
    (mk (fun w : ℕ × ℕ => colD b D0 w.1 w.2) (fun w : ℕ × ℕ => colD b D1 w.1 w.2) c
      (P (obsP u v (colD b D0))) z (t - spentS b (colD b D0)))
    (fits_colD b D0 h0) (fits_colD b D1 h1) hobs
    (by rw [legalS_iff]; exact ⟨i1, i2, by omega⟩)
    (by rw [← hobs, legalS_iff]; exact ⟨i1, i2, by omega⟩)
    c.1 c.2 (inJ_inV hcJ)
  rw [colD_out hc0, colD_in hc1, ac_J hcJ] at key
  exact col3_ne2 _ key.symm

private def IsUp (b : ℕ) (B : Finset (ℕ × ℕ)) : Prop :=
  ∀ c ∈ B, inJ b c.1 c.2 ∧ ∀ x y, inJ b x y → c.1 ≤ x → c.2 ≤ y → (x,y) ∈ B

private def dn (b : ℕ) (c : ℕ × ℕ) : Finset (ℕ × ℕ) := Finset.Icc (b+3) c.1 ×ˢ Finset.Icc (b+3) c.2

private def up (b : ℕ) (c : ℕ × ℕ) : Finset (ℕ × ℕ) := Finset.Icc c.1 (2*b+3) ×ˢ Finset.Icc c.2 (2*b+3)

private theorem mem_dn (b : ℕ) (c w : ℕ × ℕ) :
    w ∈ dn b c ↔ b+3 ≤ w.1 ∧ w.1 ≤ c.1 ∧ b+3 ≤ w.2 ∧ w.2 ≤ c.2 := by
  unfold dn
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

private theorem mem_up (b : ℕ) (c w : ℕ × ℕ) :
    w ∈ up b c ↔ c.1 ≤ w.1 ∧ w.1 ≤ 2*b+3 ∧ c.2 ≤ w.2 ∧ w.2 ≤ 2*b+3 := by
  unfold up
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

private theorem classLB (b t z : ℕ) (ht : 2 ≤ t) (u : ℕ × ℕ) (v : Fin 3 → ℕ × ℕ)
    (P : Fin 3 × Fin 3 → List (ℕ × ℕ))
    (Hdec : ∀ (f g : ℕ → ℕ → Fin 3) (y : List (Option (Fin 3))), fitsP b f → fitsP b g →
         obsP u v f = obsP u v g →
         legalS b t z (P (obsP u v f)) f y → legalS b t z (P (obsP u v g)) g y →
         ∀ x y', inV b x y' → f x y' = g x y')
    (A B : Finset (ℕ × ℕ)) (hA : IsDown b A) (hB : IsUp b B) (hdisj : ∀ c ∈ A, c ∉ B)
    (huAB : u ∈ A ∨ u ∈ B)
    (hwAB : v (colD b A u.1 u.2) ∈ A ∨ v (colD b A u.1 u.2) ∈ B)
    (c : ℕ × ℕ) (hcJ : inJ b c.1 c.2) (hcA : c ∉ A) (hcB : c ∉ B) :
    (2*t+z-3) + (if c = (2*b+3,2*b+3) then 1 else 0) +
      (if A = ∅ ∧ c = (b+3,b+3) then 1 else 0)
      ≤ (P (obsP u v (colD b A))).count c := by
  have m1 : ∀ w, w ∈ A ∪ dn b c ↔ w ∈ A ∨ w ∈ dn b c := fun w => Finset.mem_union
  have m0 : ∀ w, w ∈ (A ∪ dn b c).erase c ↔ w ≠ c ∧ w ∈ A ∪ dn b c := fun w => Finset.mem_erase
  have cD1 : c ∈ A ∪ dn b c :=
    (m1 c).2 (Or.inr ((mem_dn b c c).2 ⟨hcJ.1, le_refl _, hcJ.2.2.1, le_refl _⟩))
  have down1 : IsDown b (A ∪ dn b c) := by
    intro w hw
    rcases (m1 w).1 hw with h | h
    · exact ⟨(hA w h).1, fun x y hxy hx hy => (m1 _).2 (Or.inl ((hA w h).2 x y hxy hx hy))⟩
    · rw [mem_dn] at h
      refine ⟨by unfold inJ at *; omega, fun x y hxy hx hy => (m1 _).2 (Or.inr ?_)⟩
      rw [mem_dn]; unfold inJ at hxy; dsimp only; omega
  have down0 : IsDown b ((A ∪ dn b c).erase c) := by
    intro w hw
    obtain ⟨hwc, hw1⟩ := (m0 w).1 hw
    refine ⟨(down1 w hw1).1, fun x y hxy hx hy =>
      (m0 _).2 ⟨?_, (down1 w hw1).2 x y hxy hx hy⟩⟩
    intro hxyc
    have h1 : c.1 = x := (congrArg Prod.fst hxyc).symm
    have h2 : c.2 = y := (congrArg Prod.snd hxyc).symm
    rcases (m1 w).1 hw1 with h | h
    · apply hcA
      have := (hA w h).2 x y hxy hx hy
      rw [hxyc] at this
      exact this
    · rw [mem_dn] at h
      apply hwc
      exact Prod.ext (by omega) (by omega)
  have cls : ∀ w, (w ∈ A ∨ w ∈ B) →
      ((w ∈ (A ∪ dn b c).erase c ↔ w ∈ A) ∧ (w ∈ A ∪ dn b c ↔ w ∈ A)) := by
    intro w hw
    have hnd : w ∈ B → w ∉ dn b c := by
      intro hwB hwd
      rw [mem_dn] at hwd
      exact hcB ((hB w hwB).2 c.1 c.2 hcJ (by omega) (by omega))
    rcases hw with hw | hw
    · have hwc : w ≠ c := fun e => hcA (e ▸ hw)
      exact ⟨⟨fun _ => hw, fun _ => (m0 w).2 ⟨hwc, (m1 w).2 (Or.inl hw)⟩⟩,
        ⟨fun _ => hw, fun _ => (m1 w).2 (Or.inl hw)⟩⟩
    · have hwA : w ∉ A := fun h => hdisj w h hw
      have hw1 : w ∉ A ∪ dn b c := by
        intro h
        rcases (m1 w).1 h with h | h
        · exact hwA h
        · exact hnd hw h
      exact ⟨⟨fun h => absurd ((m0 w).1 h).2 hw1, fun h => absurd h hwA⟩,
        ⟨fun h => absurd h hw1, fun h => absurd h hwA⟩⟩
  have obsE : ∀ D : Finset (ℕ × ℕ), (∀ w, (w ∈ A ∨ w ∈ B) → (w ∈ D ↔ w ∈ A)) →
      obsP u v (colD b D) = obsP u v (colD b A) := by
    intro D hD
    have e1 : colD b D u.1 u.2 = colD b A u.1 u.2 := colD_congr b D A u.1 u.2 (hD u huAB)
    unfold obsP
    rw [e1]
    have e2 := colD_congr b D A (v (colD b A u.1 u.2)).1 (v (colD b A u.1 u.2)).2 (hD _ hwAB)
    rw [e2]
  have o0 := obsE _ (fun w hw => (cls w hw).1)
  have o1 := obsE _ (fun w hw => (cls w hw).2)
  have nc := need_count b t z ht u v P Hdec _ _ down0 down1 c hcJ
    (fun h => ((m0 c).1 h).1 rfl) cD1
    (fun w hw => ⟨fun h => ((m0 w).1 h).2, fun h => (m0 w).2 ⟨hw, h⟩⟩) (o0.trans o1.symm)
  rw [o0] at nc
  have s0 := spent_D b (colD b ((A ∪ dn b c).erase c)) _ (fun _ _ _ => rfl)
  have s1 := spent_D b (colD b (A ∪ dn b c)) _ (fun _ _ _ => rfl)
  rw [s0, s1] at nc
  have b1 : (if (2*b+3,2*b+3) ∈ A ∪ dn b c then 0 else 1) +
      (if c = (2*b+3,2*b+3) then 1 else 0) ≤ 1 := by
    by_cases h : c = (2*b+3,2*b+3)
    · rw [if_pos (h ▸ cD1), if_pos h]
    · rw [if_neg h]; split_ifs <;> omega
  have b0 : (if (b+3,b+3) ∈ (A ∪ dn b c).erase c then 1 else 0) +
      (if A = ∅ ∧ c = (b+3,b+3) then 1 else 0) ≤ 1 := by
    by_cases h : A = ∅ ∧ c = (b+3,b+3)
    · rw [if_neg (fun h' => ((m0 _).1 h').1 h.2.symm), if_pos h]
    · rw [if_neg h]; split_ifs <;> omega
  have b2 : (if (b+3,b+3) ∈ A ∪ dn b c then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b3 : (if (2*b+3,2*b+3) ∈ (A ∪ dn b c).erase c then 0 else 1) ≤ 1 := by
    split_ifs <;> omega
  omega

private theorem classUB (b t z : ℕ) (ht : 2 ≤ t) (f g : ℕ → ℕ → Fin 3) (Df Dg : Finset (ℕ × ℕ))
    (hDf : IsDown b Df) (hDg : IsDown b Dg)
    (hfD : ∀ x y, inV b x y → f x y = colD b Df x y)
    (hgD : ∀ x y, inV b x y → g x y = colD b Dg x y)
    (A B : Finset (ℕ × ℕ))
    (hAf : ∀ c ∈ A, c ∈ Df) (hAg : ∀ c ∈ A, c ∈ Dg)
    (hBf : ∀ c ∈ B, c ∉ Df) (hBg : ∀ c ∈ B, c ∉ Dg)
    (hne : (b+3,b+3) ∈ A ∨ (2*b+3,2*b+3) ∈ B)
    (bank : List (ℕ × ℕ))
    (h1 : ∀ c : ℕ × ℕ, inJ b c.1 c.2 → c ∉ A → c ∉ B → 2*t+z-3 ≤ bank.count c)
    (h2 : (2*b+3,2*b+3) ∉ A → (2*b+3,2*b+3) ∉ B → 2*t+z-3+1 ≤ bank.count (2*b+3,2*b+3))
    (h3 : (b+3,b+3) ∉ A → (b+3,b+3) ∉ B → 2*t+z-3+1 ≤ bank.count (b+3,b+3))
    (y : List (Option (Fin 3)))
    (lf : legalS b t z bank f y) (lg : legalS b t z bank g y) :
    ∀ x y', inV b x y' → f x y' = g x y' := by
  rw [legalS_iff] at lf lg
  obtain ⟨len, nz, ef⟩ := lf
  obtain ⟨_, _, eg⟩ := lg
  have sf := spent_D b f Df hfD
  have sg := spent_D b g Dg hgD
  have hb : inJ b (b+3) (b+3) := by unfold inJ; omega
  have htp : inJ b (2*b+3) (2*b+3) := by unfold inJ; omega
  have diff : ∀ c : ℕ × ℕ, inJ b c.1 c.2 → ¬ (c ∈ Df ↔ c ∈ Dg) →
      bank.count c + spentS b f + spentS b g ≤ z + 2*t := by
    intro c hcJ hne'
    have hFG : (fun w : ℕ × ℕ => f w.1 w.2) c ≠ (fun w : ℕ × ℕ => g w.1 w.2) c := by
      show f c.1 c.2 ≠ g c.1 c.2
      rw [hfD _ _ (inJ_inV hcJ), hgD _ _ (inJ_inV hcJ)]
      by_cases hm : c ∈ Df
      · have hm' : c ∉ Dg := fun h => hne' ⟨fun _ => h, fun _ => hm⟩
        rw [colD_in hm, colD_out hm', ac_J hcJ]
        exact col3_ne2 _
      · have hm' : c ∈ Dg := by
          by_contra h
          exact hne' ⟨fun h' => absurd h' hm, fun h' => absurd h' h⟩
        rw [colD_out hm, colD_in hm', ac_J hcJ]
        exact (col3_ne2 _).symm
    have := count_le (fun w : ℕ × ℕ => f w.1 w.2) (fun w : ℕ × ℕ => g w.1 w.2) c hFG bank y len
    omega
  have key : ∀ c : ℕ × ℕ, inJ b c.1 c.2 → (c ∈ Df ↔ c ∈ Dg) := by
    intro c hcJ
    by_contra hne'
    have hcA : c ∉ A := fun h => hne' ⟨fun _ => hAg c h, fun _ => hAf c h⟩
    have hcB : c ∉ B :=
      fun h => hne' ⟨fun h' => absurd h' (hBf c h), fun h' => absurd h' (hBg c h)⟩
    have d1 := diff c hcJ hne'
    have c1 := h1 c hcJ hcA hcB
    have botf : c ∈ Df → (b+3,b+3) ∈ Df := fun h => (hDf c h).2 _ _ hb hcJ.1 hcJ.2.2.1
    have botg : c ∈ Dg → (b+3,b+3) ∈ Dg := fun h => (hDg c h).2 _ _ hb hcJ.1 hcJ.2.2.1
    have topf : (2*b+3,2*b+3) ∈ Df → c ∈ Df :=
      fun h => (hDf _ h).2 c.1 c.2 hcJ hcJ.2.1 hcJ.2.2.2
    have topg : (2*b+3,2*b+3) ∈ Dg → c ∈ Dg :=
      fun h => (hDg _ h).2 c.1 c.2 hcJ hcJ.2.1 hcJ.2.2.2
    rw [sf, sg] at d1
    rcases hne with hbA | htB
    · have q1 := hAf _ hbA
      have q2 := hAg _ hbA
      rw [if_pos q1, if_pos q2] at d1
      by_cases q3 : (2*b+3,2*b+3) ∈ Df <;> by_cases q4 : (2*b+3,2*b+3) ∈ Dg
      · exact hne' ⟨fun _ => topg q4, fun _ => topf q3⟩
      · have d2 := diff (2*b+3,2*b+3) htp (fun h => q4 (h.1 q3))
        rw [sf, sg, if_pos q1, if_pos q2, if_pos q3, if_neg q4] at d2
        have := h2 (fun h => q4 (hAg _ h)) (fun h => hBf _ h q3)
        omega
      · have d2 := diff (2*b+3,2*b+3) htp (fun h => q3 (h.2 q4))
        rw [sf, sg, if_pos q1, if_pos q2, if_neg q3, if_pos q4] at d2
        have := h2 (fun h => q3 (hAf _ h)) (fun h => hBg _ h q4)
        omega
      · rw [if_neg q3, if_neg q4] at d1; omega
    · have q3 := hBf _ htB
      have q4 := hBg _ htB
      rw [if_neg q3, if_neg q4] at d1
      by_cases q1 : (b+3,b+3) ∈ Df <;> by_cases q2 : (b+3,b+3) ∈ Dg
      · rw [if_pos q1, if_pos q2] at d1; omega
      · have d2 := diff (b+3,b+3) hb (fun h => q2 (h.1 q1))
        rw [sf, sg, if_pos q1, if_neg q2, if_neg q3, if_neg q4] at d2
        have := h3 (fun h => q2 (hAg _ h)) (fun h => hBf _ h q1)
        omega
      · have d2 := diff (b+3,b+3) hb (fun h => q1 (h.2 q2))
        rw [sf, sg, if_neg q1, if_pos q2, if_neg q3, if_neg q4] at d2
        have := h3 (fun h => q1 (hAf _ h)) (fun h => hBg _ h q2)
        omega
      · exact hne' ⟨fun h => absurd (botf h) q1, fun h => absurd (botg h) q2⟩
  intro x y' hv
  rw [hfD _ _ hv, hgD _ _ hv]
  apply colD_congr
  by_cases hj : inJ b x y'
  · exact key (x,y') hj
  · exact ⟨fun h => absurd (hDf _ h).1 hj, fun h => absurd (hDg _ h).1 hj⟩

private theorem arithNE_int (α β γ δ S : ℤ) (h0 : 0 ≤ α) (h0' : 0 ≤ β) (hab : α + β ≤ S)
    (hγ : γ ≤ S) (hδ : δ ≤ S) (hg0 : 0 ≤ γ) (hd0 : 0 ≤ δ)
    (h1 : 25*(S*S) < 64*(γ*δ)) (h2 : 25*(S*S) ≤ 64*(α*β + (S-γ)*(S-δ))) : False := by
  have hP : 4*(α*β) ≤ S*S := by
    nlinarith [sq_nonneg (α-β), mul_self_le_mul_self (by linarith : (0:ℤ) ≤ α+β) hab]
  have hq : 4*(γ*δ) ≤ (γ+δ)*(γ+δ) := by nlinarith [sq_nonneg (γ-δ)]
  have hγ0 : 0 < γ := by
    rcases hg0.eq_or_lt with h | h
    · rw [← h] at h1; nlinarith [mul_self_nonneg S]
    · exact h
  have hS : 0 < S := by linarith
  have h5 : 4*(γ+δ) ≤ 5*S := by
    by_contra hc
    have hc' : 0 < 4*(γ+δ) - 5*S := by linarith
    nlinarith [mul_pos hc' (by linarith : (0:ℤ) < 11*S - 4*(γ+δ))]
  nlinarith [mul_self_le_mul_self (by linarith : (0:ℤ) ≤ 4*(γ+δ)) h5]

private theorem amgm (α β S : ℕ) (h : α + β ≤ S) : 4*(α*β) ≤ S*S := by
  zify at h ⊢
  nlinarith [sq_nonneg ((α:ℤ)-β), mul_self_le_mul_self (by positivity : (0:ℤ) ≤ (α:ℤ)+β) h]

private theorem arithNE (α β γ δ γ' δ' S : ℕ) (hg : γ + γ' = S) (hd : δ + δ' = S) (hab : α + β ≤ S) :
    64*(γ*δ) ≤ 25*(S*S) ∨ 64*(α*β+γ'*δ') < 25*(S*S) := by
  by_contra hcon
  rcases not_or.1 hcon with ⟨h1, h2⟩
  have h1 := not_le.1 h1
  have h2 := not_lt.1 h2
  zify at hg hd hab h1 h2
  have eg : (γ':ℤ) = S - γ := by linarith
  have ed : (δ':ℤ) = S - δ := by linarith
  rw [eg, ed] at h2
  have p1 : (0:ℤ) ≤ γ' := by positivity
  have p2 : (0:ℤ) ≤ δ' := by positivity
  exact arithNE_int α β γ δ S (by positivity) (by positivity) hab (by linarith) (by linarith)
    (by positivity) (by positivity) h1 h2

private theorem arithArm_int (α β γ a S : ℤ) (h0γ : 0 ≤ γ) (hga : γ ≤ α) (hβ : 0 < β)
    (hab : α + β ≤ S)
    (h1 : 25*(S*S) < 64*(α*β + γ*a)) (h2 : 25*(S*S) ≤ 64*(α*β + (S-γ)*(S-β-a))) : False := by
  have h0α : 0 ≤ α := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hc : 25*(S*S)*S < 64*(S*(α*β) + γ*(S-γ)*(S-β)) := by
    nlinarith [mul_lt_mul_of_pos_left h1 (by linarith : (0:ℤ) < S - γ),
      mul_le_mul_of_nonneg_left h2 h0γ]
  rcases le_or_gt (2*α) S with hc2 | hc2
  · have e1 : γ*(S-γ) ≤ α*(S-α) := by
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ α-γ) (by linarith : (0:ℤ) ≤ S-α-γ)]
    have e2 : γ*(S-γ)*(S-β) ≤ α*(S-α)*(S-β) := mul_le_mul_of_nonneg_right e1 (by linarith)
    have e3 : α*(α*β) ≤ α*(α*(S-α)) := by
      apply mul_le_mul_of_nonneg_left _ h0α
      apply mul_le_mul_of_nonneg_left _ h0α
      linarith
    have e4a : 0 ≤ 24*(S*S) - 16*(S*α) - 32*(α*α) := by
      nlinarith [mul_le_mul_of_nonneg_left hc2 hS0,
        mul_self_le_mul_self (by linarith : (0:ℤ) ≤ 2*α) hc2]
    have e4 : 0 ≤ (S-2*α)*(24*(S*S) - 16*(S*α) - 32*(α*α)) :=
      mul_nonneg (by linarith) e4a
    have e5 : 0 ≤ S*S*S := by positivity
    nlinarith [e2, e3, e4, e5, hc]
  · have f1 : 4*(γ*(S-γ)) ≤ S*S := by nlinarith [sq_nonneg (S-2*γ)]
    have f2 : 4*(γ*(S-γ)*(S-β)) ≤ S*S*(S-β) := by
      nlinarith [mul_le_mul_of_nonneg_right f1 (by linarith : (0:ℤ) ≤ S-β)]
    have f3 : β*(4*α-S) ≤ (S-α)*(4*α-S) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have f4 : 64*(α*β) + 16*(S*(S-β)) ≤ 25*(S*S) := by nlinarith [sq_nonneg (8*α-5*S)]
    have f5 : S*(64*(α*β) + 16*(S*(S-β))) ≤ S*(25*(S*S)) := mul_le_mul_of_nonneg_left f4 hS0
    nlinarith [f2, f5, hc]

private theorem arithArm (α β γ a γ' δ' S : ℕ) (hg : γ + γ' = S) (hd : β + a + δ' = S) (hga : γ ≤ α)
    (hab : α + β ≤ S) (hβ : 0 < β) :
    64*(α*β + γ*a) ≤ 25*(S*S) ∨ 64*(α*β + γ'*δ') < 25*(S*S) := by
  by_contra hcon
  rcases not_or.1 hcon with ⟨h1, h2⟩
  have h1 := not_le.1 h1
  have h2 := not_lt.1 h2
  zify at hg hd hga hab hβ h1 h2
  have eg : (γ':ℤ) = S - γ := by linarith
  have ed : (δ':ℤ) = S - β - a := by linarith
  rw [eg, ed] at h2
  exact arithArm_int α β γ a S (by positivity) hga hβ hab h1 h2

private theorem card_rect (x0 x1 y0 y1 : ℕ) :
    (Finset.Icc x0 x1 ×ˢ Finset.Icc y0 y1).card = (x1+1-x0)*(y1+1-y0) := by
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]

private theorem card_dn (b i j : ℕ) : (dn b (b+3+i, b+3+j)).card = (i+1)*(j+1) := by
  unfold dn
  rw [card_rect]
  congr 1 <;> omega

private theorem card_up (b i j : ℕ) : (up b (b+3+i, b+3+j)).card = (b+1-i)*(b+1-j) := by
  unfold up
  rw [card_rect]
  congr 1 <;> omega

private theorem isDown_dn (b : ℕ) (c : ℕ × ℕ) (hc : inJ b c.1 c.2) : IsDown b (dn b c) := by
  intro w hw
  rw [mem_dn] at hw
  refine ⟨by unfold inJ at *; omega, fun x y hxy hx hy => ?_⟩
  rw [mem_dn]; unfold inJ at hxy; dsimp only; omega

private theorem isUp_up (b : ℕ) (c : ℕ × ℕ) (hc : inJ b c.1 c.2) : IsUp b (up b c) := by
  intro w hw
  rw [mem_up] at hw
  refine ⟨by unfold inJ at *; omega, fun x y hxy hx hy => ?_⟩
  rw [mem_up]; unfold inJ at hxy; dsimp only; omega

private theorem isUp_empty (b : ℕ) : IsUp b ∅ := by
  intro c hc; simp at hc

private theorem big_false (b : ℕ) (hb : 0 < b) (h : 64*((b+1)*(b+1)) ≤ 25*((b+2)*(b+2))) : False := by
  nlinarith

private theorem geoP (b : ℕ) (hb : 0 < b) (i j k l : ℕ) (hi : i ≤ b) (hj : j ≤ b) (hk : k ≤ b)
    (hl : l ≤ b) (hne : ¬ (k = i ∧ l = j)) (hsum : i + j ≤ b) :
    ∃ (A B : Finset (ℕ × ℕ)) (Φ e : ℕ), IsDown b A ∧ IsUp b B ∧ (∀ c ∈ A, c ∉ B) ∧
      (b+3+i, b+3+j) ∈ A ∧ ((b+3+k, b+3+l) ∈ A ∨ (b+3+k, b+3+l) ∈ B) ∧
      A.card + B.card ≤ Φ ∧ (e = 1 → (2*b+3,2*b+3) ∉ A ∧ (2*b+3,2*b+3) ∉ B) ∧
      ((e = 1 ∧ 64*Φ ≤ 25*((b+2)*(b+2))) ∨ (e = 0 ∧ 64*Φ < 25*((b+2)*(b+2)))) := by
  have hu : inJ b (b+3+i, b+3+j).1 (b+3+i, b+3+j).2 := by unfold inJ; dsimp only; omega
  have hw : inJ b (b+3+k, b+3+l).1 (b+3+k, b+3+l).2 := by unfold inJ; dsimp only; omega
  have cases4 : (i ≤ k ∧ j ≤ l) ∨ (k ≤ i ∧ l ≤ j) ∨ (k < i ∧ j < l) ∨ (i < k ∧ l < j) := by
    omega
  rcases cases4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hbig : 64*((k+1)*(l+1)) ≤ 25*((b+2)*(b+2))
    · refine ⟨dn b (b+3+k, b+3+l), ∅, (k+1)*(l+1), 1, isDown_dn b _ hw, isUp_empty b,
        fun c _ => by simp, ?_, Or.inl ?_, ?_, ?_, Or.inl ⟨rfl, hbig⟩⟩
      · rw [mem_dn]; dsimp only; omega
      · rw [mem_dn]; dsimp only; omega
      · rw [card_dn, Finset.card_empty]; omega
      · intro _
        refine ⟨fun h => ?_, by simp⟩
        rw [mem_dn] at h
        dsimp only at h
        have e1 : k = b := by omega
        have e2 : l = b := by omega
        rw [e1, e2] at hbig
        exact big_false b hb hbig
    · refine ⟨dn b (b+3+i, b+3+j), up b (b+3+k, b+3+l),
        (i+1)*(j+1) + (b+1-k)*(b+1-l), 0, isDown_dn b _ hu, isUp_up b _ hw, ?_, ?_, Or.inr ?_,
        ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · intro c hc hc'
        rw [mem_dn] at hc; rw [mem_up] at hc'
        dsimp only at hc hc'
        exact hne ⟨by omega, by omega⟩
      · rw [mem_dn]; dsimp only; omega
      · rw [mem_up]; dsimp only; omega
      · rw [card_dn, card_up]
      · intro h; omega
      · rcases arithNE (i+1) (j+1) (k+1) (l+1) (b+1-k) (b+1-l) (b+2) (by omega) (by omega)
          (by omega) with h | h
        · exact absurd h hbig
        · exact h
  · refine ⟨dn b (b+3+i, b+3+j), ∅, (i+1)*(j+1), 1, isDown_dn b _ hu, isUp_empty b,
      fun c _ => by simp, ?_, Or.inl ?_, ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · rw [mem_dn]; dsimp only; omega
    · rw [mem_dn]; dsimp only; omega
    · rw [card_dn, Finset.card_empty]; omega
    · intro _
      refine ⟨fun h => ?_, by simp⟩
      rw [mem_dn] at h
      dsimp only at h
      omega
    · have := amgm (i+1) (j+1) (b+2) (by omega)
      omega
  · by_cases hbig : 64*((i+1)*(j+1) + (k+1)*(l-j)) ≤ 25*((b+2)*(b+2))
    · refine ⟨dn b (b+3+i, b+3+j) ∪ (Finset.Icc (b+3) (b+3+k) ×ˢ Finset.Icc (b+3+j+1) (b+3+l)),
        ∅, (i+1)*(j+1) + (k+1)*(l-j), 1, ?_, isUp_empty b,
        fun c _ => by simp, ?_, Or.inl ?_, ?_, ?_, Or.inl ⟨rfl, hbig⟩⟩
      · intro c hc
        rw [Finset.mem_union, mem_dn, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hc
        dsimp only at hc
        refine ⟨by unfold inJ; omega, fun x y hxy hx hy => ?_⟩
        rw [Finset.mem_union, mem_dn, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        unfold inJ at hxy
        dsimp only
        omega
      · rw [Finset.mem_union, mem_dn]; dsimp only; omega
      · rw [Finset.mem_union, mem_dn, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        dsimp only; omega
      · rw [Finset.card_empty]
        have h3 := Finset.card_union_le (dn b (b+3+i, b+3+j))
          (Finset.Icc (b+3) (b+3+k) ×ˢ Finset.Icc (b+3+j+1) (b+3+l))
        rw [card_dn, card_rect] at h3
        have e1 : b+3+k+1-(b+3) = k+1 := by omega
        have e2 : b+3+l+1-(b+3+j+1) = l-j := by omega
        rw [e1, e2] at h3
        omega
      · intro _
        refine ⟨fun h => ?_, by simp⟩
        rw [Finset.mem_union, mem_dn, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
        dsimp only at h
        omega
    · refine ⟨dn b (b+3+i, b+3+j), up b (b+3+k, b+3+l),
        (i+1)*(j+1) + (b+1-k)*(b+1-l), 0, isDown_dn b _ hu, isUp_up b _ hw, ?_, ?_, Or.inr ?_,
        ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · intro c hc hc'
        rw [mem_dn] at hc; rw [mem_up] at hc'
        dsimp only at hc hc'
        omega
      · rw [mem_dn]; dsimp only; omega
      · rw [mem_up]; dsimp only; omega
      · rw [card_dn, card_up]
      · intro h; omega
      · rcases arithArm (i+1) (j+1) (k+1) (l-j) (b+1-k) (b+1-l) (b+2) (by omega) (by omega)
          (by omega) (by omega) (by omega) with h | h
        · exact absurd h hbig
        · exact h
  · by_cases hbig : 64*((j+1)*(i+1) + (l+1)*(k-i)) ≤ 25*((b+2)*(b+2))
    · refine ⟨dn b (b+3+i, b+3+j) ∪ (Finset.Icc (b+3+i+1) (b+3+k) ×ˢ Finset.Icc (b+3) (b+3+l)),
        ∅, (j+1)*(i+1) + (l+1)*(k-i), 1, ?_, isUp_empty b,
        fun c _ => by simp, ?_, Or.inl ?_, ?_, ?_, Or.inl ⟨rfl, hbig⟩⟩
      · intro c hc
        rw [Finset.mem_union, mem_dn, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hc
        dsimp only at hc
        refine ⟨by unfold inJ; omega, fun x y hxy hx hy => ?_⟩
        rw [Finset.mem_union, mem_dn, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        unfold inJ at hxy
        dsimp only
        omega
      · rw [Finset.mem_union, mem_dn]; dsimp only; omega
      · rw [Finset.mem_union, mem_dn, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        dsimp only; omega
      · rw [Finset.card_empty]
        have h3 := Finset.card_union_le (dn b (b+3+i, b+3+j))
          (Finset.Icc (b+3+i+1) (b+3+k) ×ˢ Finset.Icc (b+3) (b+3+l))
        rw [card_dn, card_rect] at h3
        have e1 : b+3+k+1-(b+3+i+1) = k-i := by omega
        have e2 : b+3+l+1-(b+3) = l+1 := by omega
        rw [e1, e2] at h3
        have e3 : (i+1)*(j+1) = (j+1)*(i+1) := Nat.mul_comm _ _
        have e4 : (k-i)*(l+1) = (l+1)*(k-i) := Nat.mul_comm _ _
        omega
      · intro _
        refine ⟨fun h => ?_, by simp⟩
        rw [Finset.mem_union, mem_dn, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
        dsimp only at h
        omega
    · refine ⟨dn b (b+3+i, b+3+j), up b (b+3+k, b+3+l),
        (j+1)*(i+1) + (b+1-l)*(b+1-k), 0, isDown_dn b _ hu, isUp_up b _ hw, ?_, ?_, Or.inr ?_,
        ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · intro c hc hc'
        rw [mem_dn] at hc; rw [mem_up] at hc'
        dsimp only at hc hc'
        omega
      · rw [mem_dn]; dsimp only; omega
      · rw [mem_up]; dsimp only; omega
      · rw [card_dn, card_up, Nat.mul_comm (i+1), Nat.mul_comm (b+1-k)]
      · intro h; omega
      · rcases arithArm (j+1) (i+1) (l+1) (k-i) (b+1-l) (b+1-k) (b+2) (by omega) (by omega)
          (by omega) (by omega) (by omega) with h | h
        · exact absurd h hbig
        · exact h

private theorem geoA (b : ℕ) (hb : 0 < b) (i j k l : ℕ) (hi : i ≤ b) (hj : j ≤ b) (hk : k ≤ b)
    (hl : l ≤ b) (hne : ¬ (k = i ∧ l = j)) (hsum : b ≤ i + j) :
    ∃ (A B : Finset (ℕ × ℕ)) (Φ e : ℕ), IsDown b A ∧ IsUp b B ∧ (∀ c ∈ A, c ∉ B) ∧
      (b+3+i, b+3+j) ∈ B ∧ ((b+3+k, b+3+l) ∈ A ∨ (b+3+k, b+3+l) ∈ B) ∧
      A.card + B.card ≤ Φ ∧ (e = 1 → A = ∅ ∧ (b+3,b+3) ∉ B) ∧
      ((e = 1 ∧ 64*Φ ≤ 25*((b+2)*(b+2))) ∨ (e = 0 ∧ 64*Φ < 25*((b+2)*(b+2)))) := by
  have hu : inJ b (b+3+i, b+3+j).1 (b+3+i, b+3+j).2 := by unfold inJ; dsimp only; omega
  have hw : inJ b (b+3+k, b+3+l).1 (b+3+k, b+3+l).2 := by unfold inJ; dsimp only; omega
  have cases4 : (k ≤ i ∧ l ≤ j) ∨ (i ≤ k ∧ j ≤ l) ∨ (k < i ∧ j < l) ∨ (i < k ∧ l < j) := by
    omega
  rcases cases4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hbig : 64*((b+1-k)*(b+1-l)) ≤ 25*((b+2)*(b+2))
    · refine ⟨∅, up b (b+3+k, b+3+l), (b+1-k)*(b+1-l), 1, isDown_empty b, isUp_up b _ hw,
        fun c hc => by simp at hc, ?_, Or.inr ?_, ?_, ?_, Or.inl ⟨rfl, hbig⟩⟩
      · rw [mem_up]; dsimp only; omega
      · rw [mem_up]; dsimp only; omega
      · rw [card_up, Finset.card_empty]; omega
      · intro _
        refine ⟨rfl, fun h => ?_⟩
        rw [mem_up] at h
        dsimp only at h
        have e1 : k = 0 := by omega
        have e2 : l = 0 := by omega
        rw [e1, e2] at hbig
        exact big_false b hb hbig
    · refine ⟨dn b (b+3+k, b+3+l), up b (b+3+i, b+3+j),
        (b+1-i)*(b+1-j) + (k+1)*(l+1), 0, isDown_dn b _ hw, isUp_up b _ hu, ?_, ?_, Or.inl ?_,
        ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · intro c hc hc'
        rw [mem_dn] at hc; rw [mem_up] at hc'
        dsimp only at hc hc'
        exact hne ⟨by omega, by omega⟩
      · rw [mem_up]; dsimp only; omega
      · rw [mem_dn]; dsimp only; omega
      · rw [card_dn, card_up]; omega
      · intro h; omega
      · rcases arithNE (b+1-i) (b+1-j) (b+1-k) (b+1-l) (k+1) (l+1) (b+2) (by omega) (by omega)
          (by omega) with h | h
        · exact absurd h hbig
        · exact h
  · refine ⟨∅, up b (b+3+i, b+3+j), (b+1-i)*(b+1-j), 1, isDown_empty b, isUp_up b _ hu,
      fun c hc => by simp at hc, ?_, Or.inr ?_, ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · rw [mem_up]; dsimp only; omega
    · rw [mem_up]; dsimp only; omega
    · rw [card_up, Finset.card_empty]; omega
    · intro _
      refine ⟨rfl, fun h => ?_⟩
      rw [mem_up] at h
      dsimp only at h
      omega
    · have := amgm (b+1-i) (b+1-j) (b+2) (by omega)
      omega
  · by_cases hbig : 64*((b+1-j)*(b+1-i) + (b+1-l)*(i-k)) ≤ 25*((b+2)*(b+2))
    · refine ⟨∅, up b (b+3+i, b+3+j) ∪
          (Finset.Icc (b+3+k) (b+3+i-1) ×ˢ Finset.Icc (b+3+l) (2*b+3)),
        (b+1-j)*(b+1-i) + (b+1-l)*(i-k), 1, isDown_empty b, ?_,
        fun c hc => by simp at hc, ?_, Or.inr ?_, ?_, ?_, Or.inl ⟨rfl, hbig⟩⟩
      · intro c hc
        rw [Finset.mem_union, mem_up, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hc
        dsimp only at hc
        refine ⟨by unfold inJ; omega, fun x y hxy hx hy => ?_⟩
        rw [Finset.mem_union, mem_up, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        unfold inJ at hxy
        dsimp only
        omega
      · rw [Finset.mem_union, mem_up]; dsimp only; omega
      · rw [Finset.mem_union, mem_up, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        dsimp only; omega
      · rw [Finset.card_empty]
        have h3 := Finset.card_union_le (up b (b+3+i, b+3+j))
          (Finset.Icc (b+3+k) (b+3+i-1) ×ˢ Finset.Icc (b+3+l) (2*b+3))
        rw [card_up, card_rect] at h3
        have e1 : b+3+i-1+1-(b+3+k) = i-k := by omega
        have e2 : 2*b+3+1-(b+3+l) = b+1-l := by omega
        rw [e1, e2] at h3
        have e3 : (b+1-i)*(b+1-j) = (b+1-j)*(b+1-i) := Nat.mul_comm _ _
        have e4 : (i-k)*(b+1-l) = (b+1-l)*(i-k) := Nat.mul_comm _ _
        omega
      · intro _
        refine ⟨rfl, fun h => ?_⟩
        rw [Finset.mem_union, mem_up, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
        dsimp only at h
        omega
    · refine ⟨dn b (b+3+k, b+3+l), up b (b+3+i, b+3+j),
        (b+1-j)*(b+1-i) + (l+1)*(k+1), 0, isDown_dn b _ hw, isUp_up b _ hu, ?_, ?_, Or.inl ?_,
        ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · intro c hc hc'
        rw [mem_dn] at hc; rw [mem_up] at hc'
        dsimp only at hc hc'
        omega
      · rw [mem_up]; dsimp only; omega
      · rw [mem_dn]; dsimp only; omega
      · rw [card_dn, card_up, Nat.mul_comm (k+1), Nat.mul_comm (b+1-i)]; omega
      · intro h; omega
      · rcases arithArm (b+1-j) (b+1-i) (b+1-l) (i-k) (l+1) (k+1) (b+2) (by omega) (by omega)
          (by omega) (by omega) (by omega) with h | h
        · exact absurd h hbig
        · exact h
  · by_cases hbig : 64*((b+1-i)*(b+1-j) + (b+1-k)*(j-l)) ≤ 25*((b+2)*(b+2))
    · refine ⟨∅, up b (b+3+i, b+3+j) ∪
          (Finset.Icc (b+3+k) (2*b+3) ×ˢ Finset.Icc (b+3+l) (b+3+j-1)),
        (b+1-i)*(b+1-j) + (b+1-k)*(j-l), 1, isDown_empty b, ?_,
        fun c hc => by simp at hc, ?_, Or.inr ?_, ?_, ?_, Or.inl ⟨rfl, hbig⟩⟩
      · intro c hc
        rw [Finset.mem_union, mem_up, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hc
        dsimp only at hc
        refine ⟨by unfold inJ; omega, fun x y hxy hx hy => ?_⟩
        rw [Finset.mem_union, mem_up, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        unfold inJ at hxy
        dsimp only
        omega
      · rw [Finset.mem_union, mem_up]; dsimp only; omega
      · rw [Finset.mem_union, mem_up, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        dsimp only; omega
      · rw [Finset.card_empty]
        have h3 := Finset.card_union_le (up b (b+3+i, b+3+j))
          (Finset.Icc (b+3+k) (2*b+3) ×ˢ Finset.Icc (b+3+l) (b+3+j-1))
        rw [card_up, card_rect] at h3
        have e1 : 2*b+3+1-(b+3+k) = b+1-k := by omega
        have e2 : b+3+j-1+1-(b+3+l) = j-l := by omega
        rw [e1, e2] at h3
        omega
      · intro _
        refine ⟨rfl, fun h => ?_⟩
        rw [Finset.mem_union, mem_up, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
        dsimp only at h
        omega
    · refine ⟨dn b (b+3+k, b+3+l), up b (b+3+i, b+3+j),
        (b+1-i)*(b+1-j) + (k+1)*(l+1), 0, isDown_dn b _ hw, isUp_up b _ hu, ?_, ?_, Or.inl ?_,
        ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · intro c hc hc'
        rw [mem_dn] at hc; rw [mem_up] at hc'
        dsimp only at hc hc'
        omega
      · rw [mem_up]; dsimp only; omega
      · rw [mem_dn]; dsimp only; omega
      · rw [card_dn, card_up]; omega
      · intro h; omega
      · rcases arithArm (b+1-i) (b+1-j) (b+1-k) (j-l) (k+1) (l+1) (b+2) (by omega) (by omega)
          (by omega) (by omega) (by omega) with h | h
        · exact absurd h hbig
        · exact h

private theorem sum_ge (Fr : Finset (ℕ × ℕ)) (m : ℕ × ℕ → ℕ) (r e : ℕ) (h : ∀ c ∈ Fr, r ≤ m c)
    (he : e = 1 → ∃ c ∈ Fr, r + 1 ≤ m c) (he' : e ≤ 1) :
    r * Fr.card + e ≤ ∑ c ∈ Fr, m c := by
  have base : ∀ T : Finset (ℕ × ℕ), (∀ c ∈ T, r ≤ m c) → r * T.card ≤ ∑ c ∈ T, m c := by
    intro T hT
    have := Finset.card_nsmul_le_sum T m r hT
    rw [smul_eq_mul, Nat.mul_comm] at this
    exact this
  rcases Nat.eq_zero_or_pos e with h0 | h0
  · rw [h0]; exact base Fr h
  · have e1 : e = 1 := by omega
    obtain ⟨c, hc, hmc⟩ := he e1
    have h1 := Finset.add_sum_erase Fr m hc
    have h2 := base (Fr.erase c) (fun x hx => h x (Finset.mem_of_mem_erase hx))
    have h3 := Finset.card_erase_add_one hc
    rw [← h3, e1, Nat.mul_succ]
    omega

private theorem card_Jf (b : ℕ) : (Jf b).card = (b+1)*(b+1) := by
  unfold Jf
  rw [card_rect]
  congr 1 <;> omega

private theorem lower_core (b t z q : ℕ) (ht : 2 ≤ t) (u : ℕ × ℕ) (v : Fin 3 → ℕ × ℕ)
    (P : Fin 3 × Fin 3 → List (ℕ × ℕ))
    (hlen : ∀ f : ℕ → ℕ → Fin 3, fitsP b f → 2 + (P (obsP u v f)).length ≤ q)
    (Hdec : ∀ (f g : ℕ → ℕ → Fin 3) (y : List (Option (Fin 3))), fitsP b f → fitsP b g →
         obsP u v f = obsP u v g →
         legalS b t z (P (obsP u v f)) f y → legalS b t z (P (obsP u v g)) g y →
         ∀ x y', inV b x y' → f x y' = g x y')
    (A B : Finset (ℕ × ℕ)) (Φ e : ℕ) (hA : IsDown b A) (hB : IsUp b B)
    (hdisj : ∀ c ∈ A, c ∉ B) (huAB : u ∈ A ∨ u ∈ B)
    (hwAB : v (colD b A u.1 u.2) ∈ A ∨ v (colD b A u.1 u.2) ∈ B)
    (hcard : A.card + B.card ≤ Φ) (he' : e ≤ 1)
    (he : e = 1 → ((2*b+3,2*b+3) ∉ A ∧ (2*b+3,2*b+3) ∉ B) ∨ (A = ∅ ∧ (b+3,b+3) ∉ B)) :
    2 + (2*t+z-3)*((b+1)*(b+1) - Φ) + e ≤ q := by
  have L := classLB b t z ht u v P Hdec A B hA hB hdisj huAB hwAB
  have hq := hlen (colD b A) (fits_colD b A hA)
  have hmem : ∀ c, c ∈ Jf b \ (A ∪ B) ↔ inJ b c.1 c.2 ∧ c ∉ A ∧ c ∉ B := by
    intro c
    rw [Finset.mem_sdiff, mem_Jf, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h.elim h2 h3⟩
  have hsum := sum_count_le (Jf b \ (A ∪ B))
    (fun c => (2*t+z-3) + (if c = (2*b+3,2*b+3) then 1 else 0) +
      (if A = ∅ ∧ c = (b+3,b+3) then 1 else 0)) (P (obsP u v (colD b A)))
    (fun c hc => L c ((hmem c).1 hc).1 ((hmem c).1 hc).2.1 ((hmem c).1 hc).2.2)
  have hge := sum_ge (Jf b \ (A ∪ B))
    (fun c => (2*t+z-3) + (if c = (2*b+3,2*b+3) then 1 else 0) +
      (if A = ∅ ∧ c = (b+3,b+3) then 1 else 0)) (2*t+z-3) e
    (fun c _ => by omega)
    (by
      intro e1
      rcases he e1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(2*b+3,2*b+3), (hmem _).2 ⟨by unfold inJ; dsimp only; omega, h1, h2⟩, ?_⟩
        rw [if_pos rfl]; omega
      · refine ⟨(b+3,b+3), (hmem _).2 ⟨by unfold inJ; dsimp only; omega, by rw [h1]; simp, h2⟩, ?_⟩
        rw [if_pos (⟨h1, rfl⟩ : A = ∅ ∧ ((b+3,b+3) : ℕ × ℕ) = (b+3,b+3))]; omega) he'
  have hc1 := Finset.le_card_sdiff (A ∪ B) (Jf b)
  have hc2 := Finset.card_union_le A B
  rw [card_Jf] at hc1
  have hc3 : (b+1)*(b+1) - Φ ≤ (Jf b \ (A ∪ B)).card := by omega
  have hc4 := Nat.mul_le_mul_left (2*t+z-3) hc3
  omega

private theorem lower (b t z q : ℕ) (hb : 0 < b) (ht : 2 ≤ t) (h : worksS b t z q) :
    ∃ Φ e : ℕ, 2 + (2*t+z-3)*((b+1)*(b+1) - Φ) + e ≤ q ∧
      ((e = 1 ∧ 64*Φ ≤ 25*((b+2)*(b+2))) ∨ (e = 0 ∧ 64*Φ < 25*((b+2)*(b+2)))) := by
  obtain ⟨u, hu, v, hv, P, _, hlen, hdec⟩ := h
  rw [mem_Js] at hu
  have hlen' : ∀ f : ℕ → ℕ → Fin 3, fitsP b f → 2 + (P (obsP u v f)).length ≤ q :=
    fun f hf => hlen f ((fitsS_iff b f).2 hf)
  have Hdec : ∀ (f g : ℕ → ℕ → Fin 3) (y : List (Option (Fin 3))), fitsP b f → fitsP b g →
         obsP u v f = obsP u v g →
         legalS b t z (P (obsP u v f)) f y → legalS b t z (P (obsP u v g)) g y →
         ∀ x y', inV b x y' → f x y' = g x y' :=
    fun f g y hf hg ho lf lg => (agreeV_iff b f g).1
      (hdec f g y ((fitsS_iff b f).2 hf) ((fitsS_iff b g).2 hg) ho lf lg)
  obtain ⟨ux, uy⟩ := u
  dsimp only at hu
  unfold inJ at hu
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hu.1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hu.2.2.1
  have hwj : ∀ k : Fin 3, ∃ k' l', v k = (b+3+k', b+3+l') ∧ k' ≤ b ∧ l' ≤ b ∧
      ¬ (k' = i ∧ l' = j) := by
    intro k
    have h1 := (hv k).1
    have h2 := (hv k).2
    rw [mem_Js] at h1
    unfold inJ at h1
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le h1.1
    obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le h1.2.2.1
    refine ⟨k', l', Prod.ext hk' hl', by omega, by omega, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact h2 (Prod.ext hk' hl')
  rcases Nat.le_total (i + j) b with hs | hs
  · obtain ⟨k, l, hvk, hk, hl, hne⟩ := hwj (col3 (b+3+i + (b+3+j) + 2))
    obtain ⟨A, B, Φ, e, hA, hB, hdisj, huA, hwAB, hcard, he, hnum⟩ :=
      geoP b hb i j k l (by omega) (by omega) hk hl hne hs
    refine ⟨Φ, e, ?_, hnum⟩
    have hcol : colD b A (b+3+i) (b+3+j) = col3 (b+3+i + (b+3+j) + 2) := colD_in huA
    exact lower_core b t z q ht (b+3+i, b+3+j) v P hlen' Hdec A B Φ e hA hB hdisj (Or.inl huA)
      (by dsimp only; rw [hcol, hvk]; exact hwAB) hcard (by omega)
      (fun e1 => Or.inl (he e1))
  · obtain ⟨k, l, hvk, hk, hl, hne⟩ := hwj (col3 (b+3+i + (b+3+j)))
    obtain ⟨A, B, Φ, e, hA, hB, hdisj, huB, hwAB, hcard, he, hnum⟩ :=
      geoA b hb i j k l (by omega) (by omega) hk hl hne hs
    refine ⟨Φ, e, ?_, hnum⟩
    have huA : (b+3+i, b+3+j) ∉ A := fun h => hdisj _ h huB
    have hcol : colD b A (b+3+i) (b+3+j) = col3 (b+3+i + (b+3+j)) := by
      rw [colD_out huA]
      exact ac_J (by unfold inJ; omega)
    exact lower_core b t z q ht (b+3+i, b+3+j) v P hlen' Hdec A B Φ e hA hB hdisj (Or.inr huB)
      (by dsimp only; rw [hcol, hvk]; exact hwAB) hcard (by omega)
      (fun e1 => Or.inr (he e1))

private def rep : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _ => []
  | (r+1), L => L ++ rep r L

private theorem rep_length (r : ℕ) (L : List (ℕ × ℕ)) : (rep r L).length = r * L.length := by
  induction r with
  | zero => simp [rep]
  | succ r ih => rw [rep, List.length_append, ih, Nat.succ_mul]; omega

private theorem rep_count (r : ℕ) (L : List (ℕ × ℕ)) (c : ℕ × ℕ) :
    (rep r L).count c = r * L.count c := by
  induction r with
  | zero => simp [rep]
  | succ r ih => rw [rep, List.count_append, ih, Nat.succ_mul]; omega

private theorem rep_mem (r : ℕ) (L : List (ℕ × ℕ)) (c : ℕ × ℕ) (h : c ∈ rep r L) : c ∈ L := by
  induction r with
  | zero => simp [rep] at h
  | succ r ih =>
    rw [rep, List.mem_append] at h
    rcases h with h | h
    · exact h
    · exact ih h

private theorem bank_facts (b r Φ : ℕ) (A B : Finset (ℕ × ℕ)) (X : List (ℕ × ℕ))
    (hsub : ∀ c ∈ A ∪ B, inJ b c.1 c.2) (hcard : Φ ≤ (A ∪ B).card)
    (hX : X = [] ∨ X = [(2*b+3,2*b+3)] ∨ X = [(b+3,b+3)]) :
    (∀ w ∈ rep r (Jf b \ (A ∪ B)).toList ++ X, inJ b w.1 w.2) ∧
    (rep r (Jf b \ (A ∪ B)).toList ++ X).length ≤ r*((b+1)*(b+1) - Φ) + 1 ∧
    (∀ c : ℕ × ℕ, inJ b c.1 c.2 → c ∉ A → c ∉ B →
      r ≤ (rep r (Jf b \ (A ∪ B)).toList ++ X).count c) ∧
    (X = [(2*b+3,2*b+3)] → (2*b+3,2*b+3) ∉ A → (2*b+3,2*b+3) ∉ B →
      r + 1 ≤ (rep r (Jf b \ (A ∪ B)).toList ++ X).count (2*b+3,2*b+3)) ∧
    (X = [(b+3,b+3)] → (b+3,b+3) ∉ A → (b+3,b+3) ∉ B →
      r + 1 ≤ (rep r (Jf b \ (A ∪ B)).toList ++ X).count (b+3,b+3)) := by
  have hmemL : ∀ c : ℕ × ℕ, inJ b c.1 c.2 → c ∉ A → c ∉ B →
      1 ≤ (Jf b \ (A ∪ B)).toList.count c := by
    intro c hc hA hB
    apply List.count_pos_iff.2
    rw [Finset.mem_toList, Finset.mem_sdiff, mem_Jf, Finset.mem_union]
    exact ⟨hc, fun h => h.elim hA hB⟩
  have hcnt : ∀ c : ℕ × ℕ, inJ b c.1 c.2 → c ∉ A → c ∉ B →
      r ≤ (rep r (Jf b \ (A ∪ B)).toList).count c := by
    intro c hc hA hB
    rw [rep_count]
    exact Nat.le_mul_of_pos_right r (hmemL c hc hA hB)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [List.mem_append] at hw
    rcases hw with hw | hw
    · have := rep_mem _ _ _ hw
      rw [Finset.mem_toList, Finset.mem_sdiff, mem_Jf] at this
      exact this.1
    · rcases hX with h | h | h
      · rw [h] at hw; simp at hw
      · rw [h] at hw; simp at hw; rw [hw]; unfold inJ; dsimp only; omega
      · rw [h] at hw; simp at hw; rw [hw]; unfold inJ; dsimp only; omega
  · rw [List.length_append, rep_length, Finset.length_toList]
    have hsub' : A ∪ B ⊆ Jf b := fun c hc => (mem_Jf b c).2 (hsub c hc)
    have h1 := Finset.card_sdiff_add_card_eq_card hsub'
    rw [card_Jf] at h1
    have h2 : (Jf b \ (A ∪ B)).card ≤ (b+1)*(b+1) - Φ := by omega
    have h3 := Nat.mul_le_mul_left r h2
    have h4 : X.length ≤ 1 := by
      rcases hX with h | h | h <;> rw [h] <;> simp
    omega
  · intro c hc hA hB
    rw [List.count_append]
    have := hcnt c hc hA hB
    omega
  · intro hX' hA hB
    rw [List.count_append, hX']
    have := hcnt (2*b+3,2*b+3) (by unfold inJ; dsimp only; omega) hA hB
    rw [List.count_singleton_self]
    omega
  · intro hX' hA hB
    rw [List.count_append, hX']
    have := hcnt (b+3,b+3) (by unfold inJ; dsimp only; omega) hA hB
    rw [List.count_singleton_self]
    omega

private def kU (b i j : ℕ) : Fin 3 := col3 (b+3+i + (b+3+j) + 2)

private def vU (b i j k m : ℕ) (c : Fin 3) : ℕ × ℕ :=
  if c = kU b i j then (b+3+k, b+3+k) else (b+3+m, b+3+m)

private def clsA (b i j k m : ℕ) (o : Fin 3 × Fin 3) : Finset (ℕ × ℕ) :=
  if o.1 = kU b i j then
    (if o.2 = col3 (b+3+k + (b+3+k) + 2) then dn b (b+3+k, b+3+k) else dn b (b+3+i, b+3+j))
  else (if o.2 = col3 (b+3+m + (b+3+m) + 2) then dn b (b+3+m, b+3+m) else ∅)

private def clsB (b i j k m : ℕ) (o : Fin 3 × Fin 3) : Finset (ℕ × ℕ) :=
  if o.1 = kU b i j then
    (if o.2 = col3 (b+3+k + (b+3+k) + 2) then ∅ else up b (b+3+k, b+3+k))
  else (if o.2 = col3 (b+3+m + (b+3+m) + 2) then up b (b+3+i, b+3+j) else up b (b+3+m, b+3+m))

private def clsX (b i j k m : ℕ) (o : Fin 3 × Fin 3) : List (ℕ × ℕ) :=
  if o.1 = kU b i j then
    (if o.2 = col3 (b+3+k + (b+3+k) + 2) then [(2*b+3,2*b+3)] else [])
  else (if o.2 = col3 (b+3+m + (b+3+m) + 2) then [] else [(b+3,b+3)])

private noncomputable def bankU (b r i j k m : ℕ) (o : Fin 3 × Fin 3) : List (ℕ × ℕ) :=
  rep r (Jf b \ (clsA b i j k m o ∪ clsB b i j k m o)).toList ++ clsX b i j k m o

private theorem cls_cases (b i j k m : ℕ) (o : Fin 3 × Fin 3) :
    (clsA b i j k m o = dn b (b+3+k, b+3+k) ∧ clsB b i j k m o = ∅ ∧
      clsX b i j k m o = [(2*b+3,2*b+3)]) ∨
    (clsA b i j k m o = dn b (b+3+i, b+3+j) ∧ clsB b i j k m o = up b (b+3+k, b+3+k) ∧
      clsX b i j k m o = []) ∨
    (clsA b i j k m o = dn b (b+3+m, b+3+m) ∧ clsB b i j k m o = up b (b+3+i, b+3+j) ∧
      clsX b i j k m o = []) ∨
    (clsA b i j k m o = ∅ ∧ clsB b i j k m o = up b (b+3+m, b+3+m) ∧
      clsX b i j k m o = [(b+3,b+3)]) := by
  unfold clsA clsB clsX
  by_cases h1 : o.1 = kU b i j
  · by_cases h2 : o.2 = col3 (b+3+k + (b+3+k) + 2)
    · refine Or.inl ⟨?_, ?_, ?_⟩ <;> rw [if_pos h1, if_pos h2]
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩) <;> rw [if_pos h1, if_neg h2]
  · by_cases h2 : o.2 = col3 (b+3+m + (b+3+m) + 2)
    · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)) <;> rw [if_neg h1, if_pos h2]
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩)) <;> rw [if_neg h1, if_neg h2]

private theorem card_union_disj (A B : Finset (ℕ × ℕ)) (h : ∀ c ∈ A, c ∉ B) :
    (A ∪ B).card = A.card + B.card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : A ∩ B = ∅ := by
    ext c
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    exact h c
  rw [h2, Finset.card_empty] at h1
  omega

private theorem static (b r i j k m Φ : ℕ) (hik : i < k) (hjk : j ≤ k) (hmi : m ≤ i) (hmj : m ≤ j)
    (hne : m < i ∨ m < j) (hkm : k + m = b) (hij : i + j = b)
    (hΦ1 : Φ ≤ (k+1)*(k+1)) (hΦ2 : Φ ≤ (i+1)*(j+1) + (m+1)*(m+1)) (o : Fin 3 × Fin 3) :
    (∀ w ∈ bankU b r i j k m o, inJ b w.1 w.2) ∧
    (bankU b r i j k m o).length ≤ r*((b+1)*(b+1) - Φ) + 1 ∧
    ((b+3,b+3) ∈ clsA b i j k m o ∨ (2*b+3,2*b+3) ∈ clsB b i j k m o) ∧
    (∀ c : ℕ × ℕ, inJ b c.1 c.2 → c ∉ clsA b i j k m o → c ∉ clsB b i j k m o →
      r ≤ (bankU b r i j k m o).count c) ∧
    ((2*b+3,2*b+3) ∉ clsA b i j k m o → (2*b+3,2*b+3) ∉ clsB b i j k m o →
      r + 1 ≤ (bankU b r i j k m o).count (2*b+3,2*b+3)) ∧
    ((b+3,b+3) ∉ clsA b i j k m o → (b+3,b+3) ∉ clsB b i j k m o →
      r + 1 ≤ (bankU b r i j k m o).count (b+3,b+3)) := by
  unfold bankU
  rcases cls_cases b i j k m o with ⟨eA, eB, eX⟩ | ⟨eA, eB, eX⟩ | ⟨eA, eB, eX⟩ | ⟨eA, eB, eX⟩
  · rw [eA, eB, eX]
    have hsub : ∀ c ∈ dn b (b+3+k, b+3+k) ∪ (∅ : Finset (ℕ × ℕ)), inJ b c.1 c.2 := by
      intro c hc
      rw [Finset.union_empty, mem_dn] at hc
      dsimp only at hc
      unfold inJ; omega
    have hcard : Φ ≤ (dn b (b+3+k, b+3+k) ∪ (∅ : Finset (ℕ × ℕ))).card := by
      rw [Finset.union_empty, card_dn]; exact hΦ1
    obtain ⟨f1, f2, f3, f4, f5⟩ := bank_facts b r Φ _ _ _ hsub hcard (Or.inr (Or.inl rfl))
    have hbot : (b+3,b+3) ∈ dn b (b+3+k, b+3+k) := by rw [mem_dn]; dsimp only; omega
    exact ⟨f1, f2, Or.inl hbot, f3, f4 rfl, fun h => absurd hbot h⟩
  · rw [eA, eB, eX]
    have hsub : ∀ c ∈ dn b (b+3+i, b+3+j) ∪ up b (b+3+k, b+3+k), inJ b c.1 c.2 := by
      intro c hc
      rw [Finset.mem_union, mem_dn, mem_up] at hc
      dsimp only at hc
      unfold inJ; omega
    have hcard : Φ ≤ (dn b (b+3+i, b+3+j) ∪ up b (b+3+k, b+3+k)).card := by
      rw [card_union_disj, card_dn, card_up]
      · have e : b+1-k = m+1 := by omega
        rw [e]; exact hΦ2
      · intro c hc hc'
        rw [mem_dn] at hc; rw [mem_up] at hc'
        dsimp only at hc hc'
        omega
    obtain ⟨f1, f2, f3, f4, f5⟩ := bank_facts b r Φ _ _ _ hsub hcard (Or.inl rfl)
    have hbot : (b+3,b+3) ∈ dn b (b+3+i, b+3+j) := by rw [mem_dn]; dsimp only; omega
    have htop : (2*b+3,2*b+3) ∈ up b (b+3+k, b+3+k) := by rw [mem_up]; dsimp only; omega
    exact ⟨f1, f2, Or.inl hbot, f3, fun _ h => absurd htop h, fun h => absurd hbot h⟩
  · rw [eA, eB, eX]
    have hsub : ∀ c ∈ dn b (b+3+m, b+3+m) ∪ up b (b+3+i, b+3+j), inJ b c.1 c.2 := by
      intro c hc
      rw [Finset.mem_union, mem_dn, mem_up] at hc
      dsimp only at hc
      unfold inJ; omega
    have hcard : Φ ≤ (dn b (b+3+m, b+3+m) ∪ up b (b+3+i, b+3+j)).card := by
      rw [card_union_disj, card_dn, card_up]
      · have e1 : b+1-i = j+1 := by omega
        have e2 : b+1-j = i+1 := by omega
        rw [e1, e2, Nat.mul_comm (j+1), Nat.add_comm]; exact hΦ2
      · intro c hc hc'
        rw [mem_dn] at hc; rw [mem_up] at hc'
        dsimp only at hc hc'
        omega
    obtain ⟨f1, f2, f3, f4, f5⟩ := bank_facts b r Φ _ _ _ hsub hcard (Or.inl rfl)
    have hbot : (b+3,b+3) ∈ dn b (b+3+m, b+3+m) := by rw [mem_dn]; dsimp only; omega
    have htop : (2*b+3,2*b+3) ∈ up b (b+3+i, b+3+j) := by rw [mem_up]; dsimp only; omega
    exact ⟨f1, f2, Or.inl hbot, f3, fun _ h => absurd htop h, fun h => absurd hbot h⟩
  · rw [eA, eB, eX]
    have hsub : ∀ c ∈ (∅ : Finset (ℕ × ℕ)) ∪ up b (b+3+m, b+3+m), inJ b c.1 c.2 := by
      intro c hc
      rw [Finset.empty_union, mem_up] at hc
      dsimp only at hc
      unfold inJ; omega
    have hcard : Φ ≤ ((∅ : Finset (ℕ × ℕ)) ∪ up b (b+3+m, b+3+m)).card := by
      rw [Finset.empty_union, card_up]
      have e : b+1-m = k+1 := by omega
      rw [e]; exact hΦ1
    obtain ⟨f1, f2, f3, f4, f5⟩ := bank_facts b r Φ _ _ _ hsub hcard (Or.inr (Or.inr rfl))
    have htop : (2*b+3,2*b+3) ∈ up b (b+3+m, b+3+m) := by rw [mem_up]; dsimp only; omega
    exact ⟨f1, f2, Or.inr htop, f3, fun _ h => absurd htop h, f5 rfl⟩

private theorem dyn (b i j k m : ℕ) (hi : i ≤ b) (hj : j ≤ b) (hk : k ≤ b) (hm : m ≤ b)
    (f : ℕ → ℕ → Fin 3) (D : Finset (ℕ × ℕ)) (hD : IsDown b D)
    (hfD : ∀ x y, inV b x y → f x y = colD b D x y) :
    (∀ c ∈ clsA b i j k m (obsP (b+3+i, b+3+j) (vU b i j k m) f), c ∈ D) ∧
    (∀ c ∈ clsB b i j k m (obsP (b+3+i, b+3+j) (vU b i j k m) f), c ∉ D) := by
  have hu : inJ b (b+3+i) (b+3+j) := by unfold inJ; omega
  have hvp : inJ b (b+3+k) (b+3+k) := by unfold inJ; omega
  have hvm : inJ b (b+3+m) (b+3+m) := by unfold inJ; omega
  have dnsub : ∀ w : ℕ × ℕ, w ∈ D → ∀ c ∈ dn b w, c ∈ D := by
    intro w hw c hc
    rw [mem_dn] at hc
    exact (hD w hw).2 c.1 c.2 (by have := (hD w hw).1; unfold inJ at *; omega) hc.2.1 hc.2.2.2
  have updisj : ∀ w : ℕ × ℕ, inJ b w.1 w.2 → w ∉ D → ∀ c ∈ up b w, c ∉ D := by
    intro w hwJ hw c hc hcD
    rw [mem_up] at hc
    exact hw ((hD c hcD).2 w.1 w.2 hwJ hc.1 hc.2.2.1)
  by_cases mu : (b+3+i, b+3+j) ∈ D
  · have e1 : f (b+3+i) (b+3+j) = kU b i j := by
      rw [hfD _ _ (inJ_inV hu), colD_in mu]; rfl
    have ev : vU b i j k m (kU b i j) = (b+3+k, b+3+k) := by unfold vU; rw [if_pos rfl]
    have ho : obsP (b+3+i, b+3+j) (vU b i j k m) f = (kU b i j, f (b+3+k) (b+3+k)) := by
      unfold obsP; dsimp only; rw [e1, ev]
    rw [ho]
    by_cases mv : (b+3+k, b+3+k) ∈ D
    · have e2 : f (b+3+k) (b+3+k) = col3 (b+3+k + (b+3+k) + 2) := by
        rw [hfD _ _ (inJ_inV hvp), colD_in mv]
      have cA : clsA b i j k m (kU b i j, f (b+3+k) (b+3+k)) = dn b (b+3+k, b+3+k) := by
        unfold clsA; dsimp only; rw [if_pos rfl, if_pos e2]
      have cB : clsB b i j k m (kU b i j, f (b+3+k) (b+3+k)) = ∅ := by
        unfold clsB; dsimp only; rw [if_pos rfl, if_pos e2]
      rw [cA, cB]
      exact ⟨dnsub _ mv, fun c hc => by simp at hc⟩
    · have e2 : f (b+3+k) (b+3+k) ≠ col3 (b+3+k + (b+3+k) + 2) := by
        rw [hfD _ _ (inJ_inV hvp), colD_out mv, ac_J hvp]; exact (col3_ne2 _).symm
      have cA : clsA b i j k m (kU b i j, f (b+3+k) (b+3+k)) = dn b (b+3+i, b+3+j) := by
        unfold clsA; dsimp only; rw [if_pos rfl, if_neg e2]
      have cB : clsB b i j k m (kU b i j, f (b+3+k) (b+3+k)) = up b (b+3+k, b+3+k) := by
        unfold clsB; dsimp only; rw [if_pos rfl, if_neg e2]
      rw [cA, cB]
      exact ⟨dnsub _ mu, updisj _ hvp mv⟩
  · have e1 : f (b+3+i) (b+3+j) ≠ kU b i j := by
      rw [hfD _ _ (inJ_inV hu), colD_out mu, ac_J hu]; exact (col3_ne2 _).symm
    have ev : vU b i j k m (f (b+3+i) (b+3+j)) = (b+3+m, b+3+m) := by
      unfold vU; rw [if_neg e1]
    have ho : obsP (b+3+i, b+3+j) (vU b i j k m) f =
        (f (b+3+i) (b+3+j), f (b+3+m) (b+3+m)) := by
      unfold obsP; dsimp only; rw [ev]
    rw [ho]
    by_cases mv : (b+3+m, b+3+m) ∈ D
    · have e2 : f (b+3+m) (b+3+m) = col3 (b+3+m + (b+3+m) + 2) := by
        rw [hfD _ _ (inJ_inV hvm), colD_in mv]
      have cA : clsA b i j k m (f (b+3+i) (b+3+j), f (b+3+m) (b+3+m)) =
          dn b (b+3+m, b+3+m) := by
        unfold clsA; dsimp only; rw [if_neg e1, if_pos e2]
      have cB : clsB b i j k m (f (b+3+i) (b+3+j), f (b+3+m) (b+3+m)) =
          up b (b+3+i, b+3+j) := by
        unfold clsB; dsimp only; rw [if_neg e1, if_pos e2]
      rw [cA, cB]
      exact ⟨dnsub _ mv, updisj _ hu mu⟩
    · have e2 : f (b+3+m) (b+3+m) ≠ col3 (b+3+m + (b+3+m) + 2) := by
        rw [hfD _ _ (inJ_inV hvm), colD_out mv, ac_J hvm]; exact (col3_ne2 _).symm
      have cA : clsA b i j k m (f (b+3+i) (b+3+j), f (b+3+m) (b+3+m)) = ∅ := by
        unfold clsA; dsimp only; rw [if_neg e1, if_neg e2]
      have cB : clsB b i j k m (f (b+3+i) (b+3+j), f (b+3+m) (b+3+m)) =
          up b (b+3+m, b+3+m) := by
        unfold clsB; dsimp only; rw [if_neg e1, if_neg e2]
      rw [cA, cB]
      exact ⟨fun c hc => by simp at hc, updisj _ hvm mv⟩

private theorem works_mono (b t z q q' : ℕ) (h : worksS b t z q) (hq : q ≤ q') : worksS b t z q' := by
  obtain ⟨u, hu, v, hv, P, hP, hlen, hdec⟩ := h
  exact ⟨u, hu, v, hv, P, hP, fun f hf => le_trans (hlen f hf) hq, hdec⟩

private theorem upper (b t z : ℕ) (hb : 0 < b) (ht : 2 ≤ t) (Φ : ℕ)
    (h1 : Φ ≤ ((5*(b+2)+7)/8)*((5*(b+2)+7)/8))
    (h2 : Φ ≤ ((b+2)/2)*(b+2-(b+2)/2) + (b+2-(5*(b+2)+7)/8)*(b+2-(5*(b+2)+7)/8)) :
    worksS b t z (3 + (2*t+z-3)*((b+1)*(b+1) - Φ)) := by
  obtain ⟨i, hi⟩ : ∃ i, (b+2)/2 = i+1 := ⟨(b+2)/2 - 1, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, b+2-(b+2)/2 = j+1 := ⟨b+2-(b+2)/2 - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, (5*(b+2)+7)/8 = k+1 := ⟨(5*(b+2)+7)/8 - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, b+2-(5*(b+2)+7)/8 = m+1 := ⟨b+2-(5*(b+2)+7)/8 - 1, by omega⟩
  rw [hk] at h1
  rw [hj, hm, hi] at h2
  have hik : i < k := by omega
  have hjk : j ≤ k := by omega
  have hmi : m ≤ i := by omega
  have hmj : m ≤ j := by omega
  have hne : m < i ∨ m < j := by omega
  have hkm : k + m = b := by omega
  have hij : i + j = b := by omega
  have ST := static b (2*t+z-3) i j k m Φ hik hjk hmi hmj hne hkm hij h1 h2
  refine ⟨(b+3+i, b+3+j), (mem_Js b _).2 (by unfold inJ; dsimp only; omega), vU b i j k m, ?_,
    bankU b (2*t+z-3) i j k m, ?_, ?_, ?_⟩
  · intro c
    unfold vU
    by_cases hc : c = kU b i j
    · rw [if_pos hc]
      refine ⟨(mem_Js b _).2 (by unfold inJ; dsimp only; omega), fun h => ?_⟩
      have h1 := congrArg Prod.fst h
      dsimp only at h1
      omega
    · rw [if_neg hc]
      refine ⟨(mem_Js b _).2 (by unfold inJ; dsimp only; omega), fun h => ?_⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      omega
  · intro o w hw
    exact (mem_Js b w).2 ((ST o).1 w hw)
  · intro f _
    have := (ST (obsP (b+3+i, b+3+j) (vU b i j k m) f)).2.1
    omega
  · intro f g y hf hg ho lf lg
    rw [fitsS_iff] at hf hg
    obtain ⟨Df, hDf, hfD⟩ := fits_struct b f hf
    obtain ⟨Dg, hDg, hgD⟩ := fits_struct b g hg
    have df := dyn b i j k m (by omega) (by omega) (by omega) (by omega) f Df hDf hfD
    have dg := dyn b i j k m (by omega) (by omega) (by omega) (by omega) g Dg hDg hgD
    rw [← ho] at dg lg
    obtain ⟨_, _, s3, s4, s5, s6⟩ := ST (obsP (b+3+i, b+3+j) (vU b i j k m) f)
    rw [agreeV_iff]
    exact classUB b t z ht f g Df Dg hDf hDg hfD hgD _ _ df.1 dg.1 df.2 dg.2 s3 _ s4 s5 s6 y
      lf lg

private theorem arith_up (b : ℕ) (hb : 0 < b) :
    25*((b+2)*(b+2)) ≤ 64*(((5*(b+2)+7)/8)*((5*(b+2)+7)/8)) ∧
    25*((b+2)*(b+2)) ≤ 64*(((b+2)/2)*(b+2-(b+2)/2) +
      (b+2-(5*(b+2)+7)/8)*(b+2-(5*(b+2)+7)/8)) + 64*(b+2) ∧
    ((5*(b+2)+7)/8)*((5*(b+2)+7)/8) ≤ (b+1)*(b+1) := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (5*(b+2)+7)/8 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = (b+2)/2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = b+2-(b+2)/2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = b+2-(5*(b+2)+7)/8 := ⟨_, rfl⟩
  rw [← hy, ← hw, ← hγ, ← hα]
  have h5 : 5*(b+2) ≤ 8*γ := by omega
  have h6 : γ ≤ b+1 := by omega
  have h7 : y = α ∨ y = α+1 := by omega
  have h8 : α + y = b+2 := by omega
  have h9 : 3*(b+2) ≤ 8*w + 7 := by omega
  refine ⟨?_, ?_, Nat.mul_le_mul h6 h6⟩
  · nlinarith [Nat.mul_le_mul h5 h5]
  · obtain ⟨S, hS⟩ : ∃ S, S = b+2 := ⟨_, rfl⟩
    rw [← hS] at h8 h9 ⊢
    have hS3 : 3 ≤ S := by omega
    zify at h7 h8 h9 hS3 ⊢
    have k1 : (S:ℤ)*S ≤ 4*((α:ℤ)*y) + 1 := by
      rcases h7 with h | h
      · rw [h] at h8 ⊢; nlinarith
      · rw [h] at h8 ⊢; nlinarith
    have k2 : (3*(S:ℤ) - 7)*(3*S-7) ≤ (8*(w:ℤ))*(8*w) :=
      mul_self_le_mul_self (by linarith) (by linarith)
    nlinarith [k1, k2]

private theorem T_main (b : ℕ) (hb : 0 < b) : ∀ t z : ℕ, 2 ≤ t →
    ∃ opt : ℕ, (∀ q : ℕ, worksS b t z q ↔ opt ≤ q) ∧
      64*(2+(2*t+z-3)*(b+1)^2) ≤ 64*opt+25*(2*t+z-3)*(b+1+1)^2 ∧
      64*opt+25*(2*t+z-3)*(b+1+1)^2 ≤ 64*(3+(2*t+z-3)*((b+1)^2+(b+1+1))) ∧
      (8 ∣ b+1+1 → opt = 3+(2*t+z-3)*((b+1)^2-25*((b+1+1)/8)^2)) := by
  intro t z ht
  classical
  have e2 : b+1+1 = b+2 := by omega
  rw [e2]
  simp only [sq]
  have hr1 : 1 ≤ 2*t+z-3 := by omega
  have upper' := upper b t z hb ht
  have lower' := fun q => lower b t z q hb ht
  obtain ⟨a1, a2, a3⟩ := arith_up b hb
  generalize 2*t+z-3 = r at *
  have hex : ∃ q, worksS b t z q := ⟨_, upper' _ (min_le_left _ _) (min_le_right _ _)⟩
  obtain ⟨opt, hspec, hmin⟩ : ∃ opt, worksS b t z opt ∧ ∀ q, worksS b t z q → opt ≤ q :=
    ⟨Nat.find hex, Nat.find_spec hex, fun q h => Nat.find_min' hex h⟩
  obtain ⟨Φ, e, hle, hnum⟩ := lower' opt hspec
  have h64 : 64*Φ ≤ 25*((b+2)*(b+2)) := by
    rcases hnum with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  refine ⟨opt, fun q => ⟨hmin q, fun h => works_mono b t z opt q hspec h⟩, ?_, ?_, ?_⟩
  · obtain ⟨M, hM⟩ : ∃ M, M = (b+1)*(b+1) - Φ := ⟨_, rfl⟩
    rw [← hM] at hle
    have h_a : r*((b+1)*(b+1)) ≤ r*M + r*Φ := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left r (by omega)
    have h_b : r*(64*Φ) ≤ r*(25*((b+2)*(b+2))) := Nat.mul_le_mul_left r h64
    nlinarith [h_a, h_b, hle]
  · have hopt := hmin _ (upper' _ (min_le_left _ _) (min_le_right _ _))
    have hm1 : 25*((b+2)*(b+2)) ≤ 64*(min (((5*(b+2)+7)/8)*((5*(b+2)+7)/8))
        (((b+2)/2)*(b+2-(b+2)/2) + (b+2-(5*(b+2)+7)/8)*(b+2-(5*(b+2)+7)/8))) + 64*(b+2) := by
      rcases le_total (((5*(b+2)+7)/8)*((5*(b+2)+7)/8))
        (((b+2)/2)*(b+2-(b+2)/2) + (b+2-(5*(b+2)+7)/8)*(b+2-(5*(b+2)+7)/8)) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; exact a2
    have hm2 : min (((5*(b+2)+7)/8)*((5*(b+2)+7)/8))
        (((b+2)/2)*(b+2-(b+2)/2) + (b+2-(5*(b+2)+7)/8)*(b+2-(5*(b+2)+7)/8)) ≤ (b+1)*(b+1) :=
      le_trans (min_le_left _ _) a3
    obtain ⟨M, hM⟩ : ∃ M, M = (b+1)*(b+1) - min (((5*(b+2)+7)/8)*((5*(b+2)+7)/8))
        (((b+2)/2)*(b+2-(b+2)/2) + (b+2-(5*(b+2)+7)/8)*(b+2-(5*(b+2)+7)/8)) := ⟨_, rfl⟩
    rw [← hM] at hopt
    have hbase : 64*M + 25*((b+2)*(b+2)) ≤ 64*((b+1)*(b+1) + (b+2)) := by omega
    nlinarith [Nat.mul_le_mul_left r hbase, hopt]
  · intro h8
    obtain ⟨m', hm'⟩ := h8
    have ed : (b+2)/8 = m' := by omega
    rw [ed]
    have eγ : (5*(b+2)+7)/8 = 5*m' := by omega
    have eα : (b+2)/2 = 4*m' := by omega
    have eα' : b+2-(b+2)/2 = 4*m' := by omega
    have eγ' : b+2-(5*(b+2)+7)/8 = 3*m' := by omega
    have hup := hmin _ (upper' (25*(m'*m')) (by rw [eγ]; nlinarith)
      (by rw [eα', eγ', eα]; nlinarith))
    have hQ : (b+2)*(b+2) = 64*(m'*m') := by rw [hm']; ring
    rw [hQ] at hnum
    have hN : 25*(m'*m') ≤ (b+1)*(b+1) := by
      have h5 : 5*m' ≤ b+1 := by omega
      have := Nat.mul_le_mul h5 h5
      nlinarith
    apply le_antisymm hup
    rcases hnum with ⟨he, h⟩ | ⟨he, h⟩
    · have := Nat.mul_le_mul_left r (show (b+1)*(b+1) - 25*(m'*m') ≤ (b+1)*(b+1) - Φ by omega)
      omega
    · have := Nat.mul_le_mul_left r
        (show (b+1)*(b+1) - 25*(m'*m') + 1 ≤ (b+1)*(b+1) - Φ by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega

end PEqualNP.Outside.L_lib_2392

theorem PEqualNP.Outside.L_lib_2392 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
         ∃ u ∈ J, ∃ v : Fin 3 → X, (∀ k, v k ∈ J ∧ v k ≠ u) ∧ ∃ P : Fin 3 × Fin 3 → List X,
           (∀ o, ∀ w ∈ P o, w ∈ J) ∧
           (let obs := fun (f : C) =>
              let k := f u.1 u.2
              let v2 := v k
              (k, f v2.1 v2.2)
            let legal := fun (f : C) (y : List (Option (Fin 3))) =>
              let bank := P (obs f)
              let word := bank.map (fun w => f w.1 w.2)
              y.length = bank.length ∧
                (y.filter (fun w => decide (w = none))).length ≤ z ∧
                spent f + ((y.zip word).filter (fun w => decide (w.1 ≠ none ∧ w.1 ≠ some w.2))).length ≤ t
            (∀ f : C, fits f → 2+(P (obs f)).length ≤ q) ∧
            ∀ (f g : C) (y : List (Option (Fin 3))), fits f → fits g → obs f = obs g →
              legal f y → legal g y → agree V f g)
       let r := 2*t+z-3
       let S := n+1
       let N := n^2
       ∃ opt : Nat, (∀ q : Nat, works q ↔ opt ≤ q) ∧
         64*(2+r*N) ≤ 64*opt+25*r*S^2 ∧
         64*opt+25*r*S^2 ≤ 64*(3+r*(N+S)) ∧
         (8 ∣ S → opt = 3+r*(N-25*(S/8)^2)))) := by
  intro b hb
  exact ⟨PEqualNP.Outside.L_lib_2392.ac b, PEqualNP.Outside.L_lib_2392.fc b, PEqualNP.Outside.L_lib_2392.T_proper b, PEqualNP.Outside.L_lib_2392.T_affine b, PEqualNP.Outside.L_lib_2392.T_full b, PEqualNP.Outside.L_lib_2392.T_ne b,
    PEqualNP.Outside.L_lib_2392.T_wind b, PEqualNP.Outside.L_lib_2392.T_main b hb⟩
