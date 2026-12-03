import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133682

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.or, [5, 15]⟩,
    ⟨GateOp.or, [7, 13]⟩,
    ⟨GateOp.and, [14, 17]⟩,
    ⟨GateOp.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_133682

open PEqualNP.Outside.L_meta_133682 in
theorem PEqualNP.Outside.L_meta_133682 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497893 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
