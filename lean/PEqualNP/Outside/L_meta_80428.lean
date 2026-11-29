import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80428

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [22, 9]⟩,
    ⟨GateOp.and, [21, 23]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [26, 9]⟩,
    ⟨GateOp.and, [25, 27]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [29, 20]⟩,
    ⟨GateOp.or, [30, 24]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80428

open PEqualNP.Outside.L_meta_80428 in
theorem PEqualNP.Outside.L_meta_80428 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23425510349 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
