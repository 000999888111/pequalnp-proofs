import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69500

open PEqualNP.CircuitLowerBounds

-- The finite checks follow 025d1ea648d39f73f5d410db7a3148c0b3b4f07c,
-- lean/PEqualNP/Outside/L_meta_61966.lean, with a different circuit.
-- Wires 0 to 5 select rows and 6 to 11 select columns.
-- Wires 16, 19, 21, and 22 are the four rectangles of the cover.
def circ : Circuit :=
  ⟨[⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 5]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [21, 22]⟩,
    ⟨GateOp.or, [23, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_69500

open PEqualNP.Outside.L_meta_69500 in
theorem PEqualNP.Outside.L_meta_69500 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14114468436 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
