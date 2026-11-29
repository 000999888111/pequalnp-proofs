import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67092

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [21, 1]⟩,
    ⟨GateOp.and, [22, 9]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [25, 23]⟩,
    ⟨GateOp.or, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_67092

open PEqualNP.Outside.L_meta_67092 in
theorem PEqualNP.Outside.L_meta_67092 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25576751676 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
