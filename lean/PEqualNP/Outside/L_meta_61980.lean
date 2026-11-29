import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61980

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [4, 9]⟩,
    ⟨GateOp.or, [7, 1]⟩,
    ⟨GateOp.or, [3, 11]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.and, [16, 20]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [21, 5]⟩,
    ⟨GateOp.and, [17, 15]⟩,
    ⟨GateOp.or, [24, 23]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [22, 0]⟩,
    ⟨GateOp.and, [26, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_61980

open PEqualNP.Outside.L_meta_61980 in
theorem PEqualNP.Outside.L_meta_61980 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46027865876 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
