import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67692

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [18, 11]⟩,
    ⟨GateOp.and, [3, 21]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [25, 26]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_67692

open PEqualNP.Outside.L_meta_67692 in
theorem PEqualNP.Outside.L_meta_67692 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62957879175 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
