import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_59100 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115379 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨(⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [17]⟩, ⟨.or, [0, 18]⟩, ⟨.and, [19, 20]⟩], 21⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
