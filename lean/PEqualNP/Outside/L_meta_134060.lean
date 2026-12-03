import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134060 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401707503240824904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [10]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩
    (by decide +kernel)
