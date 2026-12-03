import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133662

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [14, 11]⟩,
    ⟨GateOp.or, [15, 5]⟩,
    ⟨GateOp.or, [8, 4]⟩,
    ⟨GateOp.and, [13, 17]⟩,
    ⟨GateOp.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_133662

open PEqualNP.Outside.L_meta_133662 in
theorem PEqualNP.Outside.L_meta_133662 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495585 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
