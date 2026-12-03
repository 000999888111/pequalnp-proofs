import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134915 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723426012140675308 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [6]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
    (by decide +kernel)
