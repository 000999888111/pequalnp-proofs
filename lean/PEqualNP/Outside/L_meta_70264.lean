import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70264

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.and, [10, 6]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.and, [14, 11]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.and, [17, 16]⟩,
    ⟨GateOp.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_70264

open PEqualNP.Outside.L_meta_70264 in
theorem PEqualNP.Outside.L_meta_70264 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12920103 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
