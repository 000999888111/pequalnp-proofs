import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80412

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [21, 11]⟩,
    ⟨GateOp.and, [20, 22]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [24, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [26, 11]⟩,
    ⟨GateOp.and, [25, 27]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 28]⟩], 31⟩

end PEqualNP.Outside.L_meta_80412

open PEqualNP.Outside.L_meta_80412 in
theorem PEqualNP.Outside.L_meta_80412 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55415291803 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
