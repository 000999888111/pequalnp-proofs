import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69546

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [14, 0]⟩,
    ⟨GateOp.or, [2, 15]⟩,
    ⟨GateOp.and, [17, 12]⟩,
    ⟨GateOp.or, [9, 3]⟩,
    ⟨GateOp.and, [14, 13]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [16, 12]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.and, [23, 22]⟩], 24⟩

end PEqualNP.Outside.L_meta_69546

open PEqualNP.Outside.L_meta_69546 in
theorem PEqualNP.Outside.L_meta_69546 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17335651080 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
