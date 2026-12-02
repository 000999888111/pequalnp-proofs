import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131030 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084310932475364420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [9, 15]⟩], 16⟩
    (by decide +kernel)
