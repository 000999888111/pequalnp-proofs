import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74171

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [4, 11]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.and, [14, 8]⟩,
    ⟨GateOp.and, [15, 9]⟩,
    ⟨GateOp.or, [5, 16]⟩,
    ⟨GateOp.or, [20, 17]⟩,
    ⟨GateOp.or, [21, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩], 23⟩

end PEqualNP.Outside.L_meta_74171

open PEqualNP.Outside.L_meta_74171 in
theorem PEqualNP.Outside.L_meta_74171 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26988011 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
