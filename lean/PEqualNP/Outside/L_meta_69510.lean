import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69510

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [17, 1]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_69510

open PEqualNP.Outside.L_meta_69510 in
theorem PEqualNP.Outside.L_meta_69510 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3468820813 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
