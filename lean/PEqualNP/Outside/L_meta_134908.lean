import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134908 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446358097833009397 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 2]⟩,
      ⟨.and, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [6]⟩,
      ⟨.or, [8, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
