import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134930 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151762553769817072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [11]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩
    (by decide +kernel)
