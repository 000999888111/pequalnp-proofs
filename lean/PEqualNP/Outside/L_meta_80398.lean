import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80398

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [15, 5]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.and, [2, 21]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [23, 4]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [25, 10]⟩,
    ⟨GateOp.or, [26, 11]⟩,
    ⟨GateOp.and, [24, 27]⟩,
    ⟨GateOp.or, [14, 19]⟩,
    ⟨GateOp.or, [29, 22]⟩,
    ⟨GateOp.or, [30, 28]⟩], 31⟩

end PEqualNP.Outside.L_meta_80398

open PEqualNP.Outside.L_meta_80398 in
theorem PEqualNP.Outside.L_meta_80398 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60021145213 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
