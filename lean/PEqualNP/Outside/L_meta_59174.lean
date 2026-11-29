import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59174 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649534 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
