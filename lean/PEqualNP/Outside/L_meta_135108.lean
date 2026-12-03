import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135108 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13815847094985588880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 14]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
    (by decide +kernel)
