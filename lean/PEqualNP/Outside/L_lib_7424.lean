import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7424

theorem distinct4 : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → a ≠ c → d ≠ a → d ≠ b → d ≠ c → False := by
  decide

theorem col (x y : Fin 3 → Bool) :
    (∃ c : Fin 6 → Fin 3,
      c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 ∧
      (∀ j : Fin 3, x j = true → c (Fin.natAdd 3 j) ≠ c 0) ∧
      (∀ j : Fin 3, y j = true → c (Fin.natAdd 3 j) ≠ c 1 ∧ c (Fin.natAdd 3 j) ≠ c 2)) ↔
    ∀ j : Fin 3, ¬ (x j = true ∧ y j = true) := by
  constructor
  · rintro ⟨c, h01, h12, h02, hx, hy⟩ j ⟨hxj, hyj⟩
    obtain ⟨b1, b2⟩ := hy j hyj
    exact distinct4 _ _ _ _ h01 h12 h02 (hx j hxj) b1 b2
  · intro hd
    refine ⟨![0, 1, 2, if x 0 then 1 else 0, if x 1 then 1 else 0, if x 2 then 1 else 0],
      by simp, by simp, by simp, ?_, ?_⟩
    · intro j hj
      fin_cases j <;> simp_all
    · intro j hj
      have := hd j
      fin_cases j <;> simp_all

end PEqualNP.Outside.L_lib_7424

theorem PEqualNP.Outside.L_lib_7424 : (∀ (k : ℕ) (A B : Fin k → (Fin 3 → Bool) → Prop),
  (∀ x y : Fin 3 → Bool,
    (∃ c : Fin 6 → Fin 3,
      c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 ∧
      (∀ j : Fin 3, x j = true → c (Fin.natAdd 3 j) ≠ c 0) ∧
      (∀ j : Fin 3, y j = true → c (Fin.natAdd 3 j) ≠ c 1 ∧ c (Fin.natAdd 3 j) ≠ c 2)) ↔
    ∃ r : Fin k, A r x ∧ B r y) →
  8 ≤ k) := by
  intro k A B h
  have key : ∀ x y : Fin 3 → Bool,
      (∃ r : Fin k, A r x ∧ B r y) ↔ ∀ j : Fin 3, ¬ (x j = true ∧ y j = true) :=
    fun x y => (h x y).symm.trans (PEqualNP.Outside.L_lib_7424.col x y)
  have hr : ∀ x : Fin 3 → Bool, ∃ r : Fin k, A r x ∧ B r (fun j => !x j) := fun x =>
    (key x _).2 (by intro j; cases x j <;> simp)
  choose r hr using hr
  have inj : Function.Injective r := by
    intro x x' hxx
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ x' j := by
      by_contra hcon
      exact hne (funext fun i => by_contra fun h' => hcon ⟨i, h'⟩)
    cases hxj : x j <;> cases hx'j : x' j
    · exact hj (by rw [hxj, hx'j])
    · have := (key x' (fun j => !x j)).1 ⟨r x', (hr x').1, by rw [← hxx]; exact (hr x).2⟩ j
      simp [hxj, hx'j] at this
    · have := (key x (fun j => !x' j)).1 ⟨r x, (hr x).1, by rw [hxx]; exact (hr x').2⟩ j
      simp [hxj, hx'j] at this
    · exact hj (by rw [hxj, hx'j])
  have := Fintype.card_le_of_injective r inj
  simpa [Fintype.card_fun] using this
