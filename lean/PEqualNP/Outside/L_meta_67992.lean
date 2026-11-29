import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67992

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [21, 4]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [25, 10]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 26]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_67992

open PEqualNP.Outside.L_meta_67992 in
theorem PEqualNP.Outside.L_meta_67992 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65309093498 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
