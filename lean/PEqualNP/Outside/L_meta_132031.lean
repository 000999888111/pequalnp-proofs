import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132031 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12388747050914480385 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
    (by decide +kernel)
