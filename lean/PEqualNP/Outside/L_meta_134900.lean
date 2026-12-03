import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134900 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659337004799817159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [13]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [7, 16]⟩], 17⟩
    (by decide +kernel)
