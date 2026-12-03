import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135328 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6078808660169780960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
    (by decide +kernel)
