import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135538 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197596261008539660 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [2, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [8, 12]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩
    (by decide +kernel)
