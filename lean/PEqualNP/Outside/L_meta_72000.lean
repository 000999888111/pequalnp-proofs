import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72000

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [17, 6]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [20, 19]⟩], 21⟩

end PEqualNP.Outside.L_meta_72000

open PEqualNP.Outside.L_meta_72000 in
theorem PEqualNP.Outside.L_meta_72000 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20565477 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
