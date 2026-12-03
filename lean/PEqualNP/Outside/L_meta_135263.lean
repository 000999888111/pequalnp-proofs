import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135263 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13836732851019629824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [13]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩
    (by decide +kernel)
