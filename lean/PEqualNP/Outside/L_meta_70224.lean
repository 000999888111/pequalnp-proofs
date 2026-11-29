import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70224

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.and, [10, 7]⟩,
    ⟨GateOp.and, [13, 8]⟩,
    ⟨GateOp.or, [15, 16]⟩,
    ⟨GateOp.or, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_70224

open PEqualNP.Outside.L_meta_70224 in
theorem PEqualNP.Outside.L_meta_70224 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803875 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
