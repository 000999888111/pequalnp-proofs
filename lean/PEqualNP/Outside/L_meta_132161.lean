import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132161 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17366425391771741920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩
    (by decide +kernel)
