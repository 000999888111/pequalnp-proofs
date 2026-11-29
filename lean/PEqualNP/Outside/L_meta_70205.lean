import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70205

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [16, 6]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [19, 15]⟩,
    ⟨GateOp.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_70205

open PEqualNP.Outside.L_meta_70205 in
theorem PEqualNP.Outside.L_meta_70205 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771044 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
