import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61984

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [9, 0]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [16, 11]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [18, 11]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.or, [20, 17]⟩,
    ⟨GateOp.and, [18, 17]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.and, [4, 24]⟩,
    ⟨GateOp.and, [21, 23]⟩,
    ⟨GateOp.or, [22, 25]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [3, 27]⟩,
    ⟨GateOp.or, [29, 26]⟩,
    ⟨GateOp.or, [28, 30]⟩], 31⟩

end PEqualNP.Outside.L_meta_61984

open PEqualNP.Outside.L_meta_61984 in
theorem PEqualNP.Outside.L_meta_61984 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 29 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44946146279 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
