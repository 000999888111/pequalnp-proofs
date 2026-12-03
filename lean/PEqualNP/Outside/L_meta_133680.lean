import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133680

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [10, 9]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.or, [10, 4]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [6, 14]⟩,
    ⟨GateOp.or, [16, 15]⟩,
    ⟨GateOp.and, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_133680

open PEqualNP.Outside.L_meta_133680 in
theorem PEqualNP.Outside.L_meta_133680 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497891 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
