import Mathlib.Data.Fin.Basic

namespace PEqualNP.Outside.L_lib_7422

private theorem four_colors_impossible :
    ∀ a b c d : Fin 3, a ≠ b → b ≠ c → a ≠ c → d ≠ a → d ≠ b → d ≠ c → False := by
  decide +kernel

private theorem colorable_iff (x y : Fin 1 → Bool) :
    (∃ c : Fin 4 → Fin 3,
      c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 ∧
      (∀ j : Fin 1, x j = true → c (Fin.natAdd 3 j) ≠ c 0) ∧
      (∀ j : Fin 1, y j = true → c (Fin.natAdd 3 j) ≠ c 1 ∧ c (Fin.natAdd 3 j) ≠ c 2)) ↔
    ¬ (x 0 = true ∧ y 0 = true) := by
  constructor
  · rintro ⟨c, h01, h12, h02, hX, hY⟩ ⟨hx, hy⟩
    exact four_colors_impossible (c 0) (c 1) (c 2) (c (Fin.natAdd 3 (0 : Fin 1)))
      h01 h12 h02 (hX 0 hx) (hY 0 hy).1 (hY 0 hy).2
  · intro hdisjoint
    let color : Fin 4 → Fin 3 := fun i =>
      if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2
      else if x 0 = true then 1 else 0
    have hlast : Fin.natAdd 3 (0 : Fin 1) = (3 : Fin 4) := by decide
    refine ⟨color, by simp [color], by simp [color], by simp [color], ?_, ?_⟩
    · intro j hx
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rw [hlast]
      simp [color, hx]
    · intro j hy
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have hx : x 0 ≠ true := fun h => hdisjoint ⟨h, hy⟩
      rw [hlast]
      simp [color, hx]

end PEqualNP.Outside.L_lib_7422

theorem PEqualNP.Outside.L_lib_7422 : ∀ (k : ℕ) (A B : Fin k → (Fin 1 → Bool) → Prop),
  (∀ x y : Fin 1 → Bool,
    (∃ c : Fin 4 → Fin 3,
      c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 ∧
      (∀ j : Fin 1, x j = true → c (Fin.natAdd 3 j) ≠ c 0) ∧
      (∀ j : Fin 1, y j = true → c (Fin.natAdd 3 j) ≠ c 1 ∧ c (Fin.natAdd 3 j) ≠ c 2)) ↔
    ∃ r : Fin k, A r x ∧ B r y) →
  2 ≤ k := by
  intro k A B hcover
  let off : Fin 1 → Bool := fun _ => false
  let on : Fin 1 → Bool := fun _ => true
  obtain ⟨r, hAr, _⟩ := (hcover on off).mp
    ((PEqualNP.Outside.L_lib_7422.colorable_iff on off).mpr (by simp [off]))
  obtain ⟨s, _, hBs⟩ := (hcover off on).mp
    ((PEqualNP.Outside.L_lib_7422.colorable_iff off on).mpr (by simp [off]))
  have hrs : r ≠ s := by
    intro heq
    subst s
    have hcolor := (hcover on on).mpr ⟨r, hAr, hBs⟩
    exact (PEqualNP.Outside.L_lib_7422.colorable_iff on on).mp hcolor ⟨rfl, rfl⟩
  omega
