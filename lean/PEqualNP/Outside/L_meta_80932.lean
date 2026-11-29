import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80932

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [17, 13]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [21, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80932

open PEqualNP.Outside.L_meta_80932 in
theorem PEqualNP.Outside.L_meta_80932 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23787402632 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
