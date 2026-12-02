import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131093 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5512208203610521632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩,
      ⟨.or, [0, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [12, 14]⟩,
      ⟨.or, [15, 16]⟩], 17⟩
    (by decide +kernel)
