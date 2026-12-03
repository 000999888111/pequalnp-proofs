import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13441268828290961488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩
    (by decide +kernel)
