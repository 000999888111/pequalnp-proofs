import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_58322 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274893757 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨(⟨[⟨.or, [3, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [12, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
