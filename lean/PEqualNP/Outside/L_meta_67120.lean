import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67120

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.or, [19, 8]⟩,
    ⟨GateOp.and, [17, 20]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [22, 4]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [24, 8]⟩,
    ⟨GateOp.and, [23, 25]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [16, 21]⟩,
    ⟨GateOp.or, [28, 26]⟩,
    ⟨GateOp.or, [29, 27]⟩], 30⟩

end PEqualNP.Outside.L_meta_67120

open PEqualNP.Outside.L_meta_67120 in
theorem PEqualNP.Outside.L_meta_67120 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 28 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40657457020 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
