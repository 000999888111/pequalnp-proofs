import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68102

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [17, 15]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.or, [19, 11]⟩,
    ⟨GateOp.and, [12, 18]⟩,
    ⟨GateOp.and, [13, 20]⟩,
    ⟨GateOp.and, [3, 14]⟩,
    ⟨GateOp.and, [5, 16]⟩,
    ⟨GateOp.or, [21, 22]⟩,
    ⟨GateOp.or, [23, 24]⟩,
    ⟨GateOp.or, [25, 26]⟩,
    ⟨GateOp.or, [27, 8]⟩], 28⟩

end PEqualNP.Outside.L_meta_68102

open PEqualNP.Outside.L_meta_68102 in
theorem PEqualNP.Outside.L_meta_68102 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67471366111 (6 * i.val + j.val)) C) := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
