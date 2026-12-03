import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3963228137490887418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
    (by decide +kernel)
