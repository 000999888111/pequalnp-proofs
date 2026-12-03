import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134933 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14901266282447096832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩
    (by decide +kernel)
