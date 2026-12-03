import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135627 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4015824502146048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [9, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
