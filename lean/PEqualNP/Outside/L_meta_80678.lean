import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80678

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.or, [19, 11]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.or, [25, 11]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [28, 18]⟩,
    ⟨GateOp.or, [29, 21]⟩,
    ⟨GateOp.or, [30, 24]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80678

open PEqualNP.Outside.L_meta_80678 in
theorem PEqualNP.Outside.L_meta_80678 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64788914985 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
