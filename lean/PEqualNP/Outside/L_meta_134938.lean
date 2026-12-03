import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134938 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18382514023203667120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [2, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩
    (by decide +kernel)
