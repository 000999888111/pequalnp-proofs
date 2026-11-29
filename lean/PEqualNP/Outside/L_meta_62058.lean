import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62058

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [9, 17]⟩,
    ⟨GateOp.or, [18, 6]⟩,
    ⟨GateOp.and, [16, 19]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.and, [21, 14]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.or, [23, 13]⟩,
    ⟨GateOp.and, [25, 24]⟩,
    ⟨GateOp.or, [22, 26]⟩,
    ⟨GateOp.or, [20, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_62058

open PEqualNP.Outside.L_meta_62058 in
theorem PEqualNP.Outside.L_meta_62058 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22282630644 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
