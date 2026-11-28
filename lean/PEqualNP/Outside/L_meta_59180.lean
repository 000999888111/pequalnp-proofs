import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59180 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649914 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [14]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
