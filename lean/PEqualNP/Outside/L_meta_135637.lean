import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135637 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12315834138077725125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
