import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67118

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [21, 3]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [23, 9]⟩,
    ⟨GateOp.and, [22, 24]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [27, 10]⟩,
    ⟨GateOp.and, [26, 28]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [31, 25]⟩,
    ⟨GateOp.or, [32, 29]⟩,
    ⟨GateOp.or, [33, 30]⟩], 34⟩

end PEqualNP.Outside.L_meta_67118

open PEqualNP.Outside.L_meta_67118 in
theorem PEqualNP.Outside.L_meta_67118 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 29 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59525070524 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
