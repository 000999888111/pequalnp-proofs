import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67548

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [15, 1]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.and, [16, 10]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [24, 4]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.or, [14, 18]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_67548

open PEqualNP.Outside.L_meta_67548 in
theorem PEqualNP.Outside.L_meta_67548 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54427933911 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
