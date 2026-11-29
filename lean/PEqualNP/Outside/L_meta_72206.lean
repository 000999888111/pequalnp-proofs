import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72206

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [3, 13]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [4, 15]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [17, 14]⟩,
    ⟨GateOp.or, [18, 16]⟩], 19⟩

end PEqualNP.Outside.L_meta_72206

open PEqualNP.Outside.L_meta_72206 in
theorem PEqualNP.Outside.L_meta_72206 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658081 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
