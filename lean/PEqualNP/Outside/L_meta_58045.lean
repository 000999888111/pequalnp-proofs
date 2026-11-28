import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_58045 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215356 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨(⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [11, 16]⟩, ⟨.not, [17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
