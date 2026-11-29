import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67038

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [21, 11]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.or, [14, 6]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [26, 18]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_67038

open PEqualNP.Outside.L_meta_67038 in
theorem PEqualNP.Outside.L_meta_67038 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27623994892 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
