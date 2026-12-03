import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133672

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [8, 15]⟩,
    ⟨GateOp.and, [13, 17]⟩,
    ⟨GateOp.or, [5, 18]⟩,
    ⟨GateOp.and, [12, 16]⟩,
    ⟨GateOp.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_133672

open PEqualNP.Outside.L_meta_133672 in
theorem PEqualNP.Outside.L_meta_133672 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495783 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
