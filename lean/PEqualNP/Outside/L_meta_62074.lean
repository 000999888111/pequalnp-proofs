import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62074

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.or, [10, 0]⟩,
    ⟨GateOp.and, [2, 10]⟩,
    ⟨GateOp.or, [15, 11]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.or, [11, 18]⟩,
    ⟨GateOp.or, [17, 1]⟩,
    ⟨GateOp.and, [20, 3]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [19, 14]⟩,
    ⟨GateOp.or, [12, 16]⟩,
    ⟨GateOp.or, [4, 25]⟩,
    ⟨GateOp.and, [24, 21]⟩,
    ⟨GateOp.and, [23, 26]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.or, [27, 28]⟩,
    ⟨GateOp.or, [22, 30]⟩,
    ⟨GateOp.or, [31, 29]⟩], 32⟩

end PEqualNP.Outside.L_meta_62074

open PEqualNP.Outside.L_meta_62074 in
theorem PEqualNP.Outside.L_meta_62074 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51902755535 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
