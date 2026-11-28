import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58645

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.and, [3, 4]⟩
      , ⟨.or, [0, 6]⟩
      , ⟨.or, [4, 5]⟩
      , ⟨.or, [1, 8]⟩
      , ⟨.or, [7, 1]⟩
      , ⟨.and, [7, 3]⟩
      , ⟨.and, [5, 2]⟩
      , ⟨.and, [10, 8]⟩
      , ⟨.or, [13, 12]⟩
      , ⟨.or, [9, 11]⟩
      , ⟨.not, [15]⟩
      , ⟨.or, [14, 16]⟩
      ]
    output := 17 }

end PEqualNP.Outside.L_meta_58645

theorem PEqualNP.Outside.L_meta_58645 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6474805 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58645.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_58645.witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
