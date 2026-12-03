import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135532 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288106770513993735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [3, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩
    (by decide +kernel)
