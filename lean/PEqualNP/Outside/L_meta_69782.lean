import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69782

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [11, 5]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_69782

open PEqualNP.Outside.L_meta_69782 in
theorem PEqualNP.Outside.L_meta_69782 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7474241 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
