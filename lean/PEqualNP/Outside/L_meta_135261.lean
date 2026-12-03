import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135261 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758290249407789658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [3, 13]⟩, ⟨.not, [9]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩
    (by decide +kernel)
