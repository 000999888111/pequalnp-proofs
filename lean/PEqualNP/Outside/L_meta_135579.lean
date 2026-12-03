import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67554684012898976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
