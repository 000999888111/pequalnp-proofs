import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59202 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699321 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [8, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
