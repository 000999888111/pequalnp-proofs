import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_18964 : (∀ (c : Fin 5 → Fin 3),
  ∃ (ι : Fin 4 ↪ Fin 5),
    (∃ a : Fin 3, 3 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun i => c (ι i) = a)).card) ∨
    (∀ a : Fin 3, ∃ i : Fin 4, c (ι i) = a)) := by
  have h : ∀ c : Fin 5 → Fin 3, ∃ j : Fin 5,
      (∃ a : Fin 3, 3 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun i => c (j.succAbove i) = a)).card) ∨
      (∀ a : Fin 3, ∃ i : Fin 4, c (j.succAbove i) = a) := by decide +kernel
  intro c
  obtain ⟨j, hj⟩ := h c
  exact ⟨⟨j.succAbove, Fin.succAbove_right_injective⟩, hj⟩
