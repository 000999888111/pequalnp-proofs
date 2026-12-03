import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443310039766305675 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [7]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
