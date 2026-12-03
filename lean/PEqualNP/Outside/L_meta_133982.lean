import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay pattern: 9f8ab51efeea57c422e29429cb13dc689fbd0de4,
-- lean/PEqualNP/Outside/L_meta_131030.lean. Circuit replaced with the posted witness.
theorem PEqualNP.Outside.L_meta_133982 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746991575124327592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 5]⟩,
      ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 2]⟩,
      ⟨.or, [8, 10]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 11]⟩,
      ⟨.and, [12, 13]⟩, ⟨.not, [9]⟩, ⟨.and, [15, 16]⟩,
      ⟨.and, [14, 17]⟩], 18⟩
    (by decide +kernel)
