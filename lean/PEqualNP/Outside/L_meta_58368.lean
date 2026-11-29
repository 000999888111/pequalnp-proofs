import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_58368 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (815942057 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨(⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [10, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [14, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
