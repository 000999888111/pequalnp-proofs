import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73191

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [10, 3]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [14, 6]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.and, [0, 16]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [22, 20]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_73191

open PEqualNP.Outside.L_meta_73191 in
theorem PEqualNP.Outside.L_meta_73191 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661679 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
