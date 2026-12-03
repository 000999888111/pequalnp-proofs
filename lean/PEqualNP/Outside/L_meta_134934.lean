import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134934 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12264146432192941630 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
    (by decide +kernel)
