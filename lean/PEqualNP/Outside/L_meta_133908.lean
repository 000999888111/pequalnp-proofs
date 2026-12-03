import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_meta_133908_aux

open PEqualNP.CircuitLowerBounds

-- Columns 1 and 2 share a row mask, with one extra row each.
-- Columns 0 and 4 share another mask, with row 3 handled separately for column 4.
private def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [13, 5]⟩,
    ⟨.and, [14, 7]⟩, ⟨.and, [15, 8]⟩, ⟨.or, [16, 17]⟩,
    ⟨.or, [6, 10]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [19, 20]⟩,
    ⟨.or, [0, 2]⟩, ⟨.or, [22, 3]⟩, ⟨.and, [23, 11]⟩,
    ⟨.or, [9, 10]⟩, ⟨.and, [3, 25]⟩,
    ⟨.or, [18, 21]⟩, ⟨.or, [24, 26]⟩, ⟨.or, [27, 28]⟩], 29⟩

private theorem monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_133908_aux

open PEqualNP.Outside.L_meta_133908_aux in
theorem PEqualNP.Outside.L_meta_133908 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4344976887 (6 * i.val + j.val)) C) := by
  refine ⟨witness, monotone, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide +kernel
