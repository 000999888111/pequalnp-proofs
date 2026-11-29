import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62070

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [10, 0]⟩,
    ⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.and, [12, 12]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.and, [16, 2]⟩,
    ⟨GateOp.or, [4, 17]⟩,
    ⟨GateOp.or, [16, 15]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [20, 19]⟩,
    ⟨GateOp.or, [3, 18]⟩,
    ⟨GateOp.or, [20, 3]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.or, [19, 23]⟩,
    ⟨GateOp.and, [22, 14]⟩,
    ⟨GateOp.or, [9, 24]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.and, [25, 27]⟩,
    ⟨GateOp.or, [29, 28]⟩], 30⟩

end PEqualNP.Outside.L_meta_62070

open PEqualNP.Outside.L_meta_62070 in
theorem PEqualNP.Outside.L_meta_62070 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9490534030 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
