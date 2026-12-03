import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134606 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15985808335147412128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
    (by decide +kernel)
