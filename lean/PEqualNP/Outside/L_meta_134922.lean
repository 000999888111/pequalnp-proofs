import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134922 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746994865358897322 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩
    (by decide +kernel)
