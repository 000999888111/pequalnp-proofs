import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59184 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270666031 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [7, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
