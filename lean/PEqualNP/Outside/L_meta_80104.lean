import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80104

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [18, 2]⟩,
    ⟨GateOp.or, [19, 4]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [22, 3]⟩,
    ⟨GateOp.and, [23, 10]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80104

open PEqualNP.Outside.L_meta_80104 in
theorem PEqualNP.Outside.L_meta_80104 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43467506599 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
