import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61972

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [4, 11]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [16, 13]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [7, 14]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [22, 14]⟩,
    ⟨GateOp.and, [5, 12]⟩,
    ⟨GateOp.and, [21, 17]⟩,
    ⟨GateOp.or, [25, 24]⟩,
    ⟨GateOp.or, [23, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_61972

open PEqualNP.Outside.L_meta_61972 in
theorem PEqualNP.Outside.L_meta_61972 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43722216332 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
