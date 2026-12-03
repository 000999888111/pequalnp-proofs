import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6651918149842173920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
    (by decide +kernel)
