import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131169 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12440534954265643008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩ (by decide +kernel)
