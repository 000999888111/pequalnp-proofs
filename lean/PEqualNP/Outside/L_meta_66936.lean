import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66936

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [21, 8]⟩,
    ⟨GateOp.and, [3, 22]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [4, 24]⟩,
    ⟨GateOp.or, [22, 6]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_66936

open PEqualNP.Outside.L_meta_66936 in
theorem PEqualNP.Outside.L_meta_66936 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25557712162 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
