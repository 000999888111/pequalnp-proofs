import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70374

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.and, [3, 14]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [18, 12]⟩,
    ⟨GateOp.or, [19, 15]⟩,
    ⟨GateOp.or, [20, 17]⟩], 21⟩

end PEqualNP.Outside.L_meta_70374

open PEqualNP.Outside.L_meta_70374 in
theorem PEqualNP.Outside.L_meta_70374 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15962177 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
