import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72601

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [21, 20]⟩], 22⟩

end PEqualNP.Outside.L_meta_72601

open PEqualNP.Outside.L_meta_72601 in
theorem PEqualNP.Outside.L_meta_72601 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495811 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
