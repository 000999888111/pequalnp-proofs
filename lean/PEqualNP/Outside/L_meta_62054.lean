import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62054

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.or, [11, 15]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.or, [4, 13]⟩,
    ⟨GateOp.or, [3, 20]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.and, [21, 19]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.and, [14, 17]⟩,
    ⟨GateOp.and, [25, 22]⟩,
    ⟨GateOp.or, [24, 18]⟩,
    ⟨GateOp.or, [27, 26]⟩,
    ⟨GateOp.or, [23, 29]⟩,
    ⟨GateOp.or, [28, 30]⟩], 31⟩

end PEqualNP.Outside.L_meta_62054

open PEqualNP.Outside.L_meta_62054 in
theorem PEqualNP.Outside.L_meta_62054 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16934824714 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
