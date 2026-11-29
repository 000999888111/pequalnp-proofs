import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72154

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [11, 3]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [20, 19]⟩], 21⟩

end PEqualNP.Outside.L_meta_72154

open PEqualNP.Outside.L_meta_72154 in
theorem PEqualNP.Outside.L_meta_72154 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21614191 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
