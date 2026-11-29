import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62124

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.or, [5, 11]⟩,
    ⟨GateOp.or, [0, 14]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [4, 17]⟩,
    ⟨GateOp.or, [20, 18]⟩,
    ⟨GateOp.and, [15, 21]⟩,
    ⟨GateOp.or, [5, 19]⟩,
    ⟨GateOp.or, [13, 23]⟩,
    ⟨GateOp.or, [24, 7]⟩,
    ⟨GateOp.or, [12, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.and, [26, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_62124

open PEqualNP.Outside.L_meta_62124 in
theorem PEqualNP.Outside.L_meta_62124 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31923282588 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
