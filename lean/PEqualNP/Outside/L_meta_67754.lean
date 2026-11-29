import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67754

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [15, 1]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.or, [18, 5]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.or, [15, 5]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [24, 11]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_67754

open PEqualNP.Outside.L_meta_67754 in
theorem PEqualNP.Outside.L_meta_67754 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30836936975 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
