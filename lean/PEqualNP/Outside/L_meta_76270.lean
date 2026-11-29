import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76270

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.or, [4, 9]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [1, 12]⟩,
    ⟨GateOp.or, [13, 12]⟩,
    ⟨GateOp.or, [17, 5]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.and, [19, 18]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [3, 15]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_76270

open PEqualNP.Outside.L_meta_76270 in
theorem PEqualNP.Outside.L_meta_76270 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35494825497 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
