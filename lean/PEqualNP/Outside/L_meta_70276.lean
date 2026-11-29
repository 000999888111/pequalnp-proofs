import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70276

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [11, 5]⟩,
    ⟨GateOp.and, [10, 6]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.or, [16, 17]⟩,
    ⟨GateOp.or, [20, 18]⟩,
    ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_70276

open PEqualNP.Outside.L_meta_70276 in
theorem PEqualNP.Outside.L_meta_70276 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950692 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
