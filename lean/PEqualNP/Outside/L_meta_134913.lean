import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134913 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289003276224565247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [15, 16]⟩], 17⟩
    (by decide +kernel)
