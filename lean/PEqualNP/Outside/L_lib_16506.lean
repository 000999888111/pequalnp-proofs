import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16506 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465784052919107571 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
