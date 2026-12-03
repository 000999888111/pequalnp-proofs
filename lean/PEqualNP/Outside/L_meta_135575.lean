import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135575 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373654025079637967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [2, 5]⟩,
      ⟨.and, [4, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [6, 7]⟩,
      ⟨.and, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
    (by decide +kernel)
