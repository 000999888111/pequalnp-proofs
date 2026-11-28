import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_58745 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270766013 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨(⟨[⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [13]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
