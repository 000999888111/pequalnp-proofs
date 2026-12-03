import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134932 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376782558692663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [4, 11]⟩, ⟨.not, [8]⟩, ⟨.not, [12]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
    (by decide +kernel)
