import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134883 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17649885085043838859 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [2, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
    (by decide +kernel)
