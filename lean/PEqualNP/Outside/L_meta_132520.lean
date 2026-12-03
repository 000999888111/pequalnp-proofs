import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132520 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17051930702149820471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [1, 6]⟩,
      ⟨.not, [9]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [0, 11]⟩,
      ⟨.not, [7]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩
    (by decide +kernel)
