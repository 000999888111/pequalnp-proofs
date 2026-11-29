import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62112

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [1, 12]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [4, 15]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.or, [4, 17]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [8, 16]⟩,
    ⟨GateOp.and, [18, 15]⟩,
    ⟨GateOp.or, [14, 20]⟩,
    ⟨GateOp.or, [6, 21]⟩,
    ⟨GateOp.or, [23, 13]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [24, 22]⟩,
    ⟨GateOp.and, [19, 25]⟩,
    ⟨GateOp.or, [26, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_62112

open PEqualNP.Outside.L_meta_62112 in
theorem PEqualNP.Outside.L_meta_62112 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11704913664 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
