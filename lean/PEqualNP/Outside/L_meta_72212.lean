import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72212

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [18, 16]⟩,
    ⟨GateOp.or, [19, 17]⟩,
    ⟨GateOp.not, [20]⟩], 21⟩

end PEqualNP.Outside.L_meta_72212

open PEqualNP.Outside.L_meta_72212 in
theorem PEqualNP.Outside.L_meta_72212 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658147 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
