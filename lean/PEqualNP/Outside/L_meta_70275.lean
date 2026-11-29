import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70275

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [20, 18]⟩,
    ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_70275

open PEqualNP.Outside.L_meta_70275 in
theorem PEqualNP.Outside.L_meta_70275 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950691 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
