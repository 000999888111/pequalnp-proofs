import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay pattern: 58036727d85a33c9862df52423ceeb9b2c4a2c0f,
-- lean/PEqualNP/Outside/L_meta_131030.lean; circuit replaced by the posted witness.
theorem PEqualNP.Outside.L_meta_132555 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (721264382602015266 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [4, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [2, 3]⟩,
      ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [10]⟩,
      ⟨.and, [12, 13]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [14, 15]⟩], 16⟩
    (by decide +kernel)
