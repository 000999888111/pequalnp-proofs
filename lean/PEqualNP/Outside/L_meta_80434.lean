import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80434

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.and, [12, 10]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.or, [18, 5]⟩,
    ⟨GateOp.and, [19, 6]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [21, 5]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [25, 3]⟩,
    ⟨GateOp.or, [26, 5]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.and, [27, 28]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [30, 20]⟩,
    ⟨GateOp.or, [31, 24]⟩,
    ⟨GateOp.or, [32, 29]⟩], 33⟩

end PEqualNP.Outside.L_meta_80434

open PEqualNP.Outside.L_meta_80434 in
theorem PEqualNP.Outside.L_meta_80434 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46526342061 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
