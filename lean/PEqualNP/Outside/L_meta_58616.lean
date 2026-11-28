import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_58616 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376763 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨(⟨[⟨.not, [1]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [13, 18]⟩], 19⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
