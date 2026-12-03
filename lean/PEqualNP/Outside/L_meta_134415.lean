import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134415 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9410541258888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [14]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
