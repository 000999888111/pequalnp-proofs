import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72759

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [17, 6]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [11, 15]⟩,
    ⟨GateOp.or, [20, 19]⟩], 21⟩

end PEqualNP.Outside.L_meta_72759

open PEqualNP.Outside.L_meta_72759 in
theorem PEqualNP.Outside.L_meta_72759 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561381 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
