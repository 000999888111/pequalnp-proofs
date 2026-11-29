import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61966

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [12, 7]⟩,
    ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.or, [14, 6]⟩,
    ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [8, 14]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.or, [19, 18]⟩,
    ⟨GateOp.or, [2, 20]⟩,
    ⟨GateOp.or, [9, 17]⟩,
    ⟨GateOp.or, [22, 0]⟩,
    ⟨GateOp.and, [15, 4]⟩,
    ⟨GateOp.or, [23, 13]⟩,
    ⟨GateOp.and, [21, 25]⟩,
    ⟨GateOp.or, [24, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_61966

open PEqualNP.Outside.L_meta_61966 in
theorem PEqualNP.Outside.L_meta_61966 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43235452534 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
