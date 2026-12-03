import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135115 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12276681052437634899 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [13]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [10, 17]⟩], 18⟩
    (by decide +kernel)
