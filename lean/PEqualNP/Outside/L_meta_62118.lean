import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62118

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.and, [2, 2]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [10, 15]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.or, [11, 18]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.or, [20, 8]⟩,
    ⟨GateOp.and, [21, 19]⟩,
    ⟨GateOp.or, [19, 21]⟩,
    ⟨GateOp.and, [14, 23]⟩,
    ⟨GateOp.and, [11, 15]⟩,
    ⟨GateOp.or, [24, 17]⟩,
    ⟨GateOp.or, [25, 26]⟩,
    ⟨GateOp.or, [22, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_62118

open PEqualNP.Outside.L_meta_62118 in
theorem PEqualNP.Outside.L_meta_62118 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63563873974 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
