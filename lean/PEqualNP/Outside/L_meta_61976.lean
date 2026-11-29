import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61976

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.or, [19, 5]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [23, 2]⟩,
    ⟨GateOp.or, [24, 3]⟩,
    ⟨GateOp.and, [25, 10]⟩,
    ⟨GateOp.or, [14, 18]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_61976

open PEqualNP.Outside.L_meta_61976 in
theorem PEqualNP.Outside.L_meta_61976 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5234056359 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
