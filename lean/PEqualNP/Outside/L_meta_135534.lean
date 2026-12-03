import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18377765480724873301 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [12]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩
    (by decide +kernel)
