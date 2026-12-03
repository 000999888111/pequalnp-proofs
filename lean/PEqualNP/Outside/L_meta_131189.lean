import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131189 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17834385808392482918 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩ (by decide +kernel)
