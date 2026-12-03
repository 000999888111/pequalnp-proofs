import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132556 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1075817088023400928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [8]⟩,
      ⟨.or, [3, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [11]⟩,
      ⟨.and, [6, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩
    (by decide +kernel)
