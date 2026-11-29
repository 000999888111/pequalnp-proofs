import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80348

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [20, 8]⟩,
    ⟨GateOp.and, [2, 22]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.or, [25, 7]⟩,
    ⟨GateOp.or, [26, 9]⟩,
    ⟨GateOp.and, [24, 27]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [29, 21]⟩,
    ⟨GateOp.or, [30, 23]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80348

open PEqualNP.Outside.L_meta_80348 in
theorem PEqualNP.Outside.L_meta_80348 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32642353093 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
