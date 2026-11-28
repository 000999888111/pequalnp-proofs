import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57710 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877097 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [15, 12]⟩, ⟨.not, [16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
