import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58598

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.and, [1, 2]⟩
      , ⟨.or, [1, 2]⟩
      , ⟨.or, [6, 0]⟩
      , ⟨.or, [7, 0]⟩
      , ⟨.or, [8, 4]⟩
      , ⟨.not, [10]⟩
      , ⟨.and, [4, 3]⟩
      , ⟨.not, [7]⟩
      , ⟨.or, [11, 13]⟩
      , ⟨.and, [14, 9]⟩
      , ⟨.or, [12, 15]⟩
      ]
    output := 16 }

end PEqualNP.Outside.L_meta_58598

theorem PEqualNP.Outside.L_meta_58598 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4377273 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58598.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_58598.witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
