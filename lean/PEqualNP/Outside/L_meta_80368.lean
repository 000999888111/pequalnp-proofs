import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80368

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [13, 8]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.and, [16, 10]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [18, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [22, 5]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.and, [23, 24]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [26, 5]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.and, [27, 28]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [30, 21]⟩,
    ⟨GateOp.or, [31, 25]⟩,
    ⟨GateOp.or, [32, 29]⟩], 33⟩

end PEqualNP.Outside.L_meta_80368

open PEqualNP.Outside.L_meta_80368 in
theorem PEqualNP.Outside.L_meta_80368 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46687124676 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
