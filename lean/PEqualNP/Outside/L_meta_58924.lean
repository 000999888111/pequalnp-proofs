import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_58924 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2297021 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨(⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [8, 17]⟩, ⟨.not, [18]⟩, ⟨.or, [15, 19]⟩], 20⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
