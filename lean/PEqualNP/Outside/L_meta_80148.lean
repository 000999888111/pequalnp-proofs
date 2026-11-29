import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80148

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [14, 6]⟩,
    ⟨GateOp.or, [20, 7]⟩,
    ⟨GateOp.or, [21, 10]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [25, 17]⟩,
    ⟨GateOp.or, [26, 19]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_80148

open PEqualNP.Outside.L_meta_80148 in
theorem PEqualNP.Outside.L_meta_80148 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4828308229 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
