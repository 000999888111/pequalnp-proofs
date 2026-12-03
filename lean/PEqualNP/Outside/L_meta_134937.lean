import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134937 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217019416653620804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
    (by decide +kernel)
