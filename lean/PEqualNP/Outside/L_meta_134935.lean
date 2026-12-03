import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134935 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149969798814754735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [7]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
    (by decide +kernel)
