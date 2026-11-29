import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73683

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.or, [11, 3]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.or, [21, 16]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_73683

open PEqualNP.Outside.L_meta_73683 in
theorem PEqualNP.Outside.L_meta_73683 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622439 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
