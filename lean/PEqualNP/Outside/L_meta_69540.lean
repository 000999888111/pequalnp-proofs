import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69540

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.and, [20, 10]⟩,
    ⟨GateOp.or, [18, 1]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [24, 16]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_69540

open PEqualNP.Outside.L_meta_69540 in
theorem PEqualNP.Outside.L_meta_69540 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43923458256 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
