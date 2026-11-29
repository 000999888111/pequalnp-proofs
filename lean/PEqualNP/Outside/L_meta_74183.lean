import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74183

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [22, 20]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_74183

open PEqualNP.Outside.L_meta_74183 in
theorem PEqualNP.Outside.L_meta_74183 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27026159 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
