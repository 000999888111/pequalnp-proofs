import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67198

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [21, 8]⟩,
    ⟨GateOp.and, [0, 22]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.and, [4, 11]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_67198

open PEqualNP.Outside.L_meta_67198 in
theorem PEqualNP.Outside.L_meta_67198 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33947939342 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
