import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80828

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [13, 0]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80828

open PEqualNP.Outside.L_meta_80828 in
theorem PEqualNP.Outside.L_meta_80828 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34558563018 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
