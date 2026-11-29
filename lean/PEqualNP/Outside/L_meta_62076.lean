import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62076

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the rows, 6 to 11 the columns; each gate reads two earlier wires. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.and, [13, 1]⟩,
    ⟨GateOp.or, [0, 11]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.and, [3, 12]⟩,
    ⟨GateOp.or, [10, 15]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.and, [18, 21]⟩,
    ⟨GateOp.or, [5, 21]⟩,
    ⟨GateOp.or, [23, 18]⟩,
    ⟨GateOp.or, [17, 22]⟩,
    ⟨GateOp.or, [16, 25]⟩,
    ⟨GateOp.and, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_62076

open PEqualNP.Outside.L_meta_62076 in
theorem PEqualNP.Outside.L_meta_62076 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35083996127 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
