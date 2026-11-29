import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57478 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4361534 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.not, [5]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
