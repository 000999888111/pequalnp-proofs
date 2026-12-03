import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134792 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17782171543443736270 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
    (by decide +kernel)
