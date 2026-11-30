import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81072

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [17, 8]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [20, 7]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_81072

open PEqualNP.Outside.L_meta_81072 in
theorem PEqualNP.Outside.L_meta_81072 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57569453298 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
