import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66208

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [16, 9]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [19, 8]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.and, [5, 25]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [27, 18]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_66208

open PEqualNP.Outside.L_meta_66208 in
theorem PEqualNP.Outside.L_meta_66208 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53915334977 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
