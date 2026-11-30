import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80882

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [20, 7]⟩,
    ⟨GateOp.and, [19, 21]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [23, 24]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [1, 26]⟩,
    ⟨GateOp.or, [17, 22]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 27]⟩], 30⟩

end PEqualNP.Outside.L_meta_80882

open PEqualNP.Outside.L_meta_80882 in
theorem PEqualNP.Outside.L_meta_80882 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32346408223 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
