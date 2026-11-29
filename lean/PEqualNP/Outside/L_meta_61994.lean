import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61994

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [16, 8]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [20, 7]⟩,
    ⟨GateOp.or, [21, 8]⟩,
    ⟨GateOp.and, [19, 22]⟩,
    ⟨GateOp.or, [14, 6]⟩,
    ⟨GateOp.or, [24, 8]⟩,
    ⟨GateOp.or, [25, 10]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [28, 18]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_61994

open PEqualNP.Outside.L_meta_61994 in
theorem PEqualNP.Outside.L_meta_61994 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65753934370 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
