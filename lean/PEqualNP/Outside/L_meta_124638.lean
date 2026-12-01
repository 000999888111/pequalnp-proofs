import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124638

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.and, [13, 18]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_124638

open PEqualNP.Outside.L_meta_124638 in
theorem PEqualNP.Outside.L_meta_124638 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493734 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
