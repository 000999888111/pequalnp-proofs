import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62114

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.or, [10, 3]⟩,
    ⟨GateOp.or, [12, 16]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [18, 11]⟩,
    ⟨GateOp.and, [13, 20]⟩,
    ⟨GateOp.or, [4, 19]⟩,
    ⟨GateOp.and, [22, 15]⟩,
    ⟨GateOp.or, [21, 23]⟩,
    ⟨GateOp.or, [19, 16]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.and, [26, 25]⟩,
    ⟨GateOp.or, [24, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_62114

open PEqualNP.Outside.L_meta_62114 in
theorem PEqualNP.Outside.L_meta_62114 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6538641523 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
