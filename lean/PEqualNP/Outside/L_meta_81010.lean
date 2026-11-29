import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81010

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.or, [21, 10]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [25, 23]⟩,
    ⟨GateOp.or, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_81010

open PEqualNP.Outside.L_meta_81010 in
theorem PEqualNP.Outside.L_meta_81010 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62775363409 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
