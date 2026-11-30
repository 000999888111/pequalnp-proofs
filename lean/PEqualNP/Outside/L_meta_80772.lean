import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80772

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [24, 18]⟩,
    ⟨GateOp.or, [25, 3]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_80772

open PEqualNP.Outside.L_meta_80772 in
theorem PEqualNP.Outside.L_meta_80772 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6979224481 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
