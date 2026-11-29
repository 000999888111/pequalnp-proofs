import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80278

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.or, [18, 2]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [24, 2]⟩,
    ⟨GateOp.or, [25, 3]⟩,
    ⟨GateOp.or, [26, 4]⟩,
    ⟨GateOp.and, [27, 11]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [29, 21]⟩,
    ⟨GateOp.or, [30, 23]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80278

open PEqualNP.Outside.L_meta_80278 in
theorem PEqualNP.Outside.L_meta_80278 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50189556511 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
