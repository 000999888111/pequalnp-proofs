import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80050

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [13, 5]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.and, [7, 16]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [14, 20]⟩,
    ⟨GateOp.or, [21, 11]⟩,
    ⟨GateOp.and, [18, 22]⟩,
    ⟨GateOp.or, [23, 19]⟩], 24⟩

end PEqualNP.Outside.L_meta_80050

open PEqualNP.Outside.L_meta_80050 in
theorem PEqualNP.Outside.L_meta_80050 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2728398277 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
