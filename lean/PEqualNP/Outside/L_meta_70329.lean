import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70329

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.or, [11, 2]⟩,
    ⟨GateOp.and, [12, 5]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.and, [15, 6]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [19, 3]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [22, 18]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_70329

open PEqualNP.Outside.L_meta_70329 in
theorem PEqualNP.Outside.L_meta_70329 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117537 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
