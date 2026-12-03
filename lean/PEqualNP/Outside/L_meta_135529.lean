import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135529 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362785036653674303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
