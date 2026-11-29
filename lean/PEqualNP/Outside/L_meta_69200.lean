import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69200

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [17, 1]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_69200

open PEqualNP.Outside.L_meta_69200 in
theorem PEqualNP.Outside.L_meta_69200 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52661040779 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
