import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80146

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [14, 1]⟩,
    ⟨GateOp.or, [19, 4]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.and, [14, 9]⟩,
    ⟨GateOp.or, [19, 3]⟩,
    ⟨GateOp.and, [24, 10]⟩,
    ⟨GateOp.or, [13, 18]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80146

open PEqualNP.Outside.L_meta_80146 in
theorem PEqualNP.Outside.L_meta_80146 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67231034750 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
