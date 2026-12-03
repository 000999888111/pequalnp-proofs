import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131188 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17556143643686054824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩ (by decide +kernel)
