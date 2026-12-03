import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135635 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216775508493530591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [13]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
    (by decide +kernel)
