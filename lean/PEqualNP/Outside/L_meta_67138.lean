import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67138

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.or, [14, 0]⟩,
    ⟨GateOp.or, [21, 4]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.and, [24, 11]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [26, 19]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_67138

open PEqualNP.Outside.L_meta_67138 in
theorem PEqualNP.Outside.L_meta_67138 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13225311421 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
