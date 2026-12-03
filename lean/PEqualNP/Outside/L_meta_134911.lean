import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134911 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519189989487951808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [8, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
