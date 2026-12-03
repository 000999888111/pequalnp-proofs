import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14983044363418302327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩
    (by decide +kernel)
