import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135590 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422724876262410847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [10]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [15, 16]⟩], 17⟩
    (by decide +kernel)
