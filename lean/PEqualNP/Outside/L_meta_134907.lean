import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134907 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16208154818712953313 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
    (by decide +kernel)
