import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55534 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311996 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
