import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135631 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1097945566732353536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
    (by decide +kernel)
