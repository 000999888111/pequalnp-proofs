import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80420

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [20, 4]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [25, 10]⟩,
    ⟨GateOp.or, [26, 11]⟩,
    ⟨GateOp.and, [24, 27]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.or, [29, 3]⟩,
    ⟨GateOp.and, [30, 11]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [32, 23]⟩,
    ⟨GateOp.or, [33, 28]⟩,
    ⟨GateOp.or, [34, 31]⟩], 35⟩

end PEqualNP.Outside.L_meta_80420

open PEqualNP.Outside.L_meta_80420 in
theorem PEqualNP.Outside.L_meta_80420 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64266526562 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
