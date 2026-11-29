import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81118

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [19, 9]⟩,
    ⟨GateOp.and, [18, 20]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [3, 22]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [24, 7]⟩,
    ⟨GateOp.or, [25, 9]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_81118

open PEqualNP.Outside.L_meta_81118 in
theorem PEqualNP.Outside.L_meta_81118 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29762182643 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
