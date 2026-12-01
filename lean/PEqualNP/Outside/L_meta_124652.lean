import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124652

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [11, 5]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.not, [17]⟩,
    ⟨GateOp.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_124652

open PEqualNP.Outside.L_meta_124652 in
theorem PEqualNP.Outside.L_meta_124652 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559276 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
