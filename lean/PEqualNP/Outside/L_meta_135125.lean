import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135125 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12326277411913977053 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩
    (by decide +kernel)
