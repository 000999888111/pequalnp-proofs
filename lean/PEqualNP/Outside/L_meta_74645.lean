import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74645

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [11, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.or, [20, 16]⟩,
    ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_74645

open PEqualNP.Outside.L_meta_74645 in
theorem PEqualNP.Outside.L_meta_74645 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33414639 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
