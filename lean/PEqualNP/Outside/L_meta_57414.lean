import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57414 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2297532 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [0]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [15, 12]⟩], 16⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
