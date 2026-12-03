import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay pattern: 61bbcd2336b0fbfaddd532f004cd1e083b95a499,
-- lean/PEqualNP/Outside/L_meta_131030.lean. The witness and bound are for this table.
theorem PEqualNP.Outside.L_meta_133051 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684224476056167588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩,
      ⟨.and, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 11]⟩, ⟨.not, [11]⟩,
      ⟨.or, [8, 13]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
