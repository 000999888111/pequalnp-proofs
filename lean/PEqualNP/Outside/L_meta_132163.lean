import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132163 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9274037201966639786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [10, 17]⟩], 18⟩
    (by decide +kernel)
