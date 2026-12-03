import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131972 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2569360248513495176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [0, 11]⟩, ⟨.not, [11]⟩, ⟨.and, [3, 13]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
    (by decide +kernel)
