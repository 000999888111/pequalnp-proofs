import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80114

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [18, 11]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.and, [5, 13]⟩,
    ⟨GateOp.or, [0, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_80114

open PEqualNP.Outside.L_meta_80114 in
theorem PEqualNP.Outside.L_meta_80114 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30493982655 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
