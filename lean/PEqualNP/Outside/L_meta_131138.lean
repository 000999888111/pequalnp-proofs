import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441694222874053130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  apply PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 5]⟩,
      ⟨.or, [2, 4]⟩,
      ⟨.or, [1, 3]⟩,
      ⟨.not, [8]⟩,
      ⟨.not, [7]⟩,
      ⟨.and, [4, 8]⟩,
      ⟨.or, [0, 5]⟩,
      ⟨.or, [2, 12]⟩,
      ⟨.or, [10, 11]⟩,
      ⟨.and, [6, 9]⟩,
      ⟨.and, [13, 14]⟩,
      ⟨.or, [15, 16]⟩], 17⟩
  decide +kernel
