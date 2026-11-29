import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64860

-- Rows 2 and 3 share columns 1, 2, and 3; reuse their union on both branches.
private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 1]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [6, 12]⟩,
    ⟨.or, [1, 3]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [5, 15]⟩,
    ⟨.or, [7, 8]⟩, ⟨.and, [10, 17]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [13, 16]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_64860

theorem PEqualNP.Outside.L_meta_64860 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331746 (5 * i.val + j.val)) C := by
  -- Finite verification follows lean/PEqualNP/Outside/L_meta_61758.lean
  -- at 76d62fc439741a9aa8d7a455127c8a9ff22ca793, with this circuit and bound.
  refine ⟨L_meta_64860.witness, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, L_meta_64860.witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
