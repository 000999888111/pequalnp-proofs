import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68618

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [20, 2]⟩,
    ⟨GateOp.and, [21, 7]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [3, 23]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [26, 6]⟩,
    ⟨GateOp.and, [25, 27]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [29, 22]⟩,
    ⟨GateOp.or, [30, 24]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_68618

open PEqualNP.Outside.L_meta_68618 in
theorem PEqualNP.Outside.L_meta_68618 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2356296615 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
