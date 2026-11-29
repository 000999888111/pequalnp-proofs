import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66812

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [17, 11]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [0, 18]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.and, [5, 21]⟩,
    ⟨GateOp.or, [22, 23]⟩,
    ⟨GateOp.or, [24, 25]⟩,
    ⟨GateOp.or, [26, 27]⟩,
    ⟨GateOp.or, [28, 29]⟩,
    ⟨GateOp.or, [30, 31]⟩], 32⟩

end PEqualNP.Outside.L_meta_66812

open PEqualNP.Outside.L_meta_66812 in
theorem PEqualNP.Outside.L_meta_66812 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15509449339 (6 * i.val + j.val)) C) := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
