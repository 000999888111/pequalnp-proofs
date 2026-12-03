import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135520 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1225005521584396526 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩
    (by decide +kernel)
