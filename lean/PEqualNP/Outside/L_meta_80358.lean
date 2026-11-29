import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80358

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.or, [19, 5]⟩,
    ⟨GateOp.and, [20, 6]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.or, [22, 5]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [25, 5]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.and, [26, 27]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [29, 21]⟩,
    ⟨GateOp.or, [30, 24]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80358

open PEqualNP.Outside.L_meta_80358 in
theorem PEqualNP.Outside.L_meta_80358 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55739050567 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
