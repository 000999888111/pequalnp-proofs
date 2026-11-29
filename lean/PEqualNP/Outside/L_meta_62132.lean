import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62132

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [21, 1]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.or, [15, 0]⟩,
    ⟨GateOp.or, [25, 3]⟩,
    ⟨GateOp.and, [26, 10]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_62132

open PEqualNP.Outside.L_meta_62132 in
theorem PEqualNP.Outside.L_meta_62132 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24818929593 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
