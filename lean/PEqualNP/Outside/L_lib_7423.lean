import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7423

def x (i : Fin 4) (j : Fin 2) : Bool := decide (i.val / 2 ^ j.val % 2 = 1)
def y (i : Fin 4) (j : Fin 2) : Bool := !(x i j)

def gadget (x y : Fin 2 → Bool) : Prop :=
  ∃ c : Fin 5 → Fin 3,
    c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 ∧
    (∀ j : Fin 2, x j = true → c (Fin.natAdd 3 j) ≠ c 0) ∧
    (∀ j : Fin 2, y j = true → c (Fin.natAdd 3 j) ≠ c 1 ∧ c (Fin.natAdd 3 j) ≠ c 2)

lemma good (i : Fin 4) : gadget (x i) (y i) := by
  refine ⟨![0, 1, 2, if x i 0 then 1 else 0, if x i 1 then 1 else 0], ?_⟩
  fin_cases i <;> decide

lemma bad (a b : Fin 2 → Bool) (j : Fin 2) (ha : a j = true) (hb : b j = true) : ¬ gadget a b := by
  rintro ⟨c, h01, h12, h02, hx, hy⟩
  have h0 := hx j ha
  have ⟨h1, h2⟩ := hy j hb
  have h01' : (c 0).val ≠ (c 1).val := by intro he; exact h01 (Fin.ext he)
  have h12' : (c 1).val ≠ (c 2).val := by intro he; exact h12 (Fin.ext he)
  have h02' : (c 0).val ≠ (c 2).val := by intro he; exact h02 (Fin.ext he)
  have h0' : (c (Fin.natAdd 3 j)).val ≠ (c 0).val := by intro he; exact h0 (Fin.ext he)
  have h1' : (c (Fin.natAdd 3 j)).val ≠ (c 1).val := by intro he; exact h1 (Fin.ext he)
  have h2' : (c (Fin.natAdd 3 j)).val ≠ (c 2).val := by intro he; exact h2 (Fin.ext he)
  have := (c 0).isLt
  have := (c 1).isLt
  have := (c 2).isLt
  have := (c (Fin.natAdd 3 j)).isLt
  omega

lemma cross (i j : Fin 4) (h : i ≠ j) :
    ∃ t, (x i t = true ∧ y j t = true) ∨ (x j t = true ∧ y i t = true) := by
  fin_cases i <;> fin_cases j <;> simp_all [x, y]

end PEqualNP.Outside.L_lib_7423

theorem PEqualNP.Outside.L_lib_7423 :
  ∀ (k : ℕ) (A B : Fin k → (Fin 2 → Bool) → Prop),
  (∀ x y : Fin 2 → Bool,
    (∃ c : Fin 5 → Fin 3,
      c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 ∧
      (∀ j : Fin 2, x j = true → c (Fin.natAdd 3 j) ≠ c 0) ∧
      (∀ j : Fin 2, y j = true → c (Fin.natAdd 3 j) ≠ c 1 ∧ c (Fin.natAdd 3 j) ≠ c 2)) ↔
    ∃ r : Fin k, A r x ∧ B r y) →
  4 ≤ k := by
  classical
  intro k A B h
  let r : Fin 4 → Fin k := fun i => Classical.choose ((h _ _).mp (PEqualNP.Outside.L_lib_7423.good i))
  have hr (i : Fin 4) : A (r i) (PEqualNP.Outside.L_lib_7423.x i) ∧ B (r i) (PEqualNP.Outside.L_lib_7423.y i) :=
    Classical.choose_spec ((h _ _).mp (PEqualNP.Outside.L_lib_7423.good i))
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hn
    obtain ⟨t, ht | ht⟩ := PEqualNP.Outside.L_lib_7423.cross i j hn
    · apply PEqualNP.Outside.L_lib_7423.bad _ _ t ht.1 ht.2
      apply (h _ _).mpr
      exact ⟨r i, (hr i).1, hij ▸ (hr j).2⟩
    · apply PEqualNP.Outside.L_lib_7423.bad _ _ t ht.1 ht.2
      apply (h _ _).mpr
      exact ⟨r j, (hr j).1, hij ▸ (hr i).2⟩
  simpa using Fintype.card_le_of_injective r hinj
