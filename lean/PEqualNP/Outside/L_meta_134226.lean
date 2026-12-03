import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134226 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062528522785848577 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  apply PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 3]⟩,
      ⟨.not, [8]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 11]⟩, ⟨.not, [6]⟩,
      ⟨.or, [9, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩
  decide +kernel
