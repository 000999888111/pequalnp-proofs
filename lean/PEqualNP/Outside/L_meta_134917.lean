import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134917 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401651233516342366 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩
    (by decide +kernel)
