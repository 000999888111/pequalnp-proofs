import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62122

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.or, [8, 15]⟩,
    ⟨GateOp.or, [16, 8]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.and, [18, 14]⟩,
    ⟨GateOp.or, [19, 21]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.and, [23, 4]⟩,
    ⟨GateOp.or, [22, 20]⟩,
    ⟨GateOp.or, [25, 24]⟩,
    ⟨GateOp.or, [13, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_62122

open PEqualNP.Outside.L_meta_62122 in
theorem PEqualNP.Outside.L_meta_62122 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9235067356 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
