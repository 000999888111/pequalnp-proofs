import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725376032606456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩
    (by decide +kernel)
