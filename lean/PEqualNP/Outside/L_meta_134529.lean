import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134529 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8573445192332410368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩
    (by decide +kernel)
