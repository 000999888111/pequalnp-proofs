import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132177 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445242879559349041 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩
    (by decide +kernel)
