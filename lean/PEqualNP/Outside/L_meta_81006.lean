import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81006

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.and, [18, 7]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.and, [21, 10]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.or, [23, 3]⟩,
    ⟨GateOp.and, [24, 11]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [26, 8]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_81006

open PEqualNP.Outside.L_meta_81006 in
theorem PEqualNP.Outside.L_meta_81006 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24257069046 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
