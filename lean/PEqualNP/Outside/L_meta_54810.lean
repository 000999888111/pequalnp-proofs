import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54810 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104439 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 14]⟩], 15⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
