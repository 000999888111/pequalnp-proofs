import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76272

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [21, 2]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_76272

open PEqualNP.Outside.L_meta_76272 in
theorem PEqualNP.Outside.L_meta_76272 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28474785207 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
