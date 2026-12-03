import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135167 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207142350799387386 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [3, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [5, 7]⟩,
      ⟨.and, [2, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [0, 6]⟩,
      ⟨.not, [8]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [14, 16]⟩,
      ⟨.and, [9, 17]⟩], 18⟩
    (by decide +kernel)
