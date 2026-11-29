import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69582

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [19, 9]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_69582

open PEqualNP.Outside.L_meta_69582 in
theorem PEqualNP.Outside.L_meta_69582 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 26482033888 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
