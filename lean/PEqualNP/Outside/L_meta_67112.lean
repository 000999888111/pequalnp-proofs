import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67112

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [5, 18]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.and, [4, 10]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [23, 19]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩], 27⟩

end PEqualNP.Outside.L_meta_67112

open PEqualNP.Outside.L_meta_67112 in
theorem PEqualNP.Outside.L_meta_67112 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35870225031 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
