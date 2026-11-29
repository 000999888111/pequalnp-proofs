import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61998

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.or, [19, 4]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [1, 22]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_61998

open PEqualNP.Outside.L_meta_61998 in
theorem PEqualNP.Outside.L_meta_61998 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6516931800 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
