import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70306

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.and, [11, 7]⟩,
    ⟨GateOp.and, [12, 8]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [16, 15]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.not, [18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70306

open PEqualNP.Outside.L_meta_70306 in
theorem PEqualNP.Outside.L_meta_70306 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999203 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
