import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70302

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [10, 6]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [20, 17]⟩,
    ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_70302

open PEqualNP.Outside.L_meta_70302 in
theorem PEqualNP.Outside.L_meta_70302 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999170 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
