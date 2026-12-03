import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132175 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735492359319712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [9, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩
    (by decide +kernel)
