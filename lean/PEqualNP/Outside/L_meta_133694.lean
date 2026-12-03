import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133694

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [12, 9]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_133694

open PEqualNP.Outside.L_meta_133694 in
theorem PEqualNP.Outside.L_meta_133694 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20565487 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
