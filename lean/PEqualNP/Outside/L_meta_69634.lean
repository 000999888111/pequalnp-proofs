import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69634

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [17, 8]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_69634

open PEqualNP.Outside.L_meta_69634 in
theorem PEqualNP.Outside.L_meta_69634 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53917279082 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
