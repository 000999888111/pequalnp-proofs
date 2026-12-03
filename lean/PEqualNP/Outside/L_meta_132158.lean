import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132158 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17725981216081922762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩
    (by decide +kernel)
