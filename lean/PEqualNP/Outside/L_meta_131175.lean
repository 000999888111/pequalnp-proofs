import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131175 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771675634186027155 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [2, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩ (by decide +kernel)
