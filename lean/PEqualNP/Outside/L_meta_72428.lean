import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72428

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [19, 14]⟩,
    ⟨GateOp.or, [20, 16]⟩,
    ⟨GateOp.or, [21, 18]⟩], 22⟩

end PEqualNP.Outside.L_meta_72428

open PEqualNP.Outside.L_meta_72428 in
theorem PEqualNP.Outside.L_meta_72428 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616001 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
