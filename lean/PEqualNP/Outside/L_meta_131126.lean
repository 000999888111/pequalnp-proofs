import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131126 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17549396350457318144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩
    (by decide +kernel)
