import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80580

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.or, [1, 12]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.and, [15, 6]⟩,
    ⟨GateOp.and, [13, 8]⟩,
    ⟨GateOp.and, [16, 9]⟩,
    ⟨GateOp.and, [17, 10]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [22, 20]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_80580

open PEqualNP.Outside.L_meta_80580 in
theorem PEqualNP.Outside.L_meta_80580 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30538994197 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
