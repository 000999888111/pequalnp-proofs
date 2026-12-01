import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124654

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [10, 4]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_124654

open PEqualNP.Outside.L_meta_124654 in
theorem PEqualNP.Outside.L_meta_124654 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559277 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
