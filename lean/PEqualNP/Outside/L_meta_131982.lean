import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131982 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8895606534038356736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [12]⟩, ⟨.not, [11]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩
    (by decide +kernel)
