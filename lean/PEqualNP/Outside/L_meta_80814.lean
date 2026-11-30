import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80814

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.or, [0, 13]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.or, [16, 12]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [1, 13]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.and, [19, 10]⟩,
    ⟨GateOp.and, [20, 11]⟩,
    ⟨GateOp.or, [21, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 9]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_80814

open PEqualNP.Outside.L_meta_80814 in
theorem PEqualNP.Outside.L_meta_80814 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51202353803 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
