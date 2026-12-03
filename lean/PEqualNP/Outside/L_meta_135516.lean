import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135516 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229783831312994560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [6]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
    (by decide +kernel)
