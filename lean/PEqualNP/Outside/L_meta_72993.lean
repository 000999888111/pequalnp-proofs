import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72993

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [22, 16]⟩,
    ⟨GateOp.or, [23, 18]⟩,
    ⟨GateOp.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_72993

open PEqualNP.Outside.L_meta_72993 in
theorem PEqualNP.Outside.L_meta_72993 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22657379 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
