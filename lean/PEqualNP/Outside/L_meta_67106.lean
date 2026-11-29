import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67106

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [16, 8]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [1, 19]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.and, [2, 21]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [3, 23]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [25, 7]⟩,
    ⟨GateOp.and, [4, 26]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [15, 20]⟩,
    ⟨GateOp.or, [29, 22]⟩,
    ⟨GateOp.or, [30, 24]⟩,
    ⟨GateOp.or, [31, 27]⟩,
    ⟨GateOp.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_67106

open PEqualNP.Outside.L_meta_67106 in
theorem PEqualNP.Outside.L_meta_67106 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17300135837 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
