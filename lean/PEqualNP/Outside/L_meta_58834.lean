import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_58834 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115002 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨(⟨[⟨.or, [4, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.not, [18]⟩, ⟨.or, [17, 19]⟩], 20⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
