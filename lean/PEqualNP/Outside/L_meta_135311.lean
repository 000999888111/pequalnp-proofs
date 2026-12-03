import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135311 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14916149589507819319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩
    (by decide +kernel)
