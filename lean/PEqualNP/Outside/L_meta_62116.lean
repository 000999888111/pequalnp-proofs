import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62116

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.and, [12, 8]⟩,
    ⟨GateOp.and, [14, 0]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.and, [4, 14]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.or, [21, 15]⟩,
    ⟨GateOp.or, [9, 21]⟩,
    ⟨GateOp.or, [20, 2]⟩,
    ⟨GateOp.and, [23, 19]⟩,
    ⟨GateOp.or, [18, 26]⟩,
    ⟨GateOp.or, [25, 27]⟩,
    ⟨GateOp.and, [24, 22]⟩,
    ⟨GateOp.or, [29, 28]⟩], 30⟩

end PEqualNP.Outside.L_meta_62116

open PEqualNP.Outside.L_meta_62116 in
theorem PEqualNP.Outside.L_meta_62116 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8047556924 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
