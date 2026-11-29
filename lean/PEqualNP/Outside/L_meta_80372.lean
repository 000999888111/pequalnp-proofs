import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80372

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [16, 6]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.or, [13, 0]⟩,
    ⟨GateOp.and, [19, 7]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [24, 25]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [27, 0]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.and, [28, 29]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [31, 20]⟩,
    ⟨GateOp.or, [32, 23]⟩,
    ⟨GateOp.or, [33, 26]⟩,
    ⟨GateOp.or, [34, 30]⟩], 35⟩

end PEqualNP.Outside.L_meta_80372

open PEqualNP.Outside.L_meta_80372 in
theorem PEqualNP.Outside.L_meta_80372 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59815610083 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
