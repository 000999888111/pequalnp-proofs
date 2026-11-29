import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62068

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.and, [11, 14]⟩,
    ⟨GateOp.or, [17, 0]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.and, [7, 15]⟩,
    ⟨GateOp.or, [21, 0]⟩,
    ⟨GateOp.or, [3, 16]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [13, 18]⟩,
    ⟨GateOp.or, [24, 8]⟩,
    ⟨GateOp.and, [23, 27]⟩,
    ⟨GateOp.or, [25, 26]⟩,
    ⟨GateOp.and, [20, 29]⟩,
    ⟨GateOp.or, [28, 30]⟩,
    ⟨GateOp.or, [22, 31]⟩], 32⟩

end PEqualNP.Outside.L_meta_62068

open PEqualNP.Outside.L_meta_62068 in
theorem PEqualNP.Outside.L_meta_62068 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32879367309 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
