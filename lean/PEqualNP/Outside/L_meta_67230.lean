import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67230

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [17, 8]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.and, [0, 19]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [21, 4]⟩,
    ⟨GateOp.and, [22, 8]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [1, 24]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_67230

open PEqualNP.Outside.L_meta_67230 in
theorem PEqualNP.Outside.L_meta_67230 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5213736605 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
