import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66302

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.or, [17, 5]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [24, 11]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [26, 19]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_66302

open PEqualNP.Outside.L_meta_66302 in
theorem PEqualNP.Outside.L_meta_66302 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17575310653 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
