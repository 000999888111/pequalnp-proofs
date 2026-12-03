import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135601 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446548833089375854 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [10, 12]⟩, ⟨.not, [12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
    (by decide +kernel)
