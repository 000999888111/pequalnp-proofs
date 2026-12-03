import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133664

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [6, 10]⟩,
    ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.and, [9, 12]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.not, [17]⟩,
    ⟨GateOp.and, [18, 11]⟩,
    ⟨GateOp.or, [19, 16]⟩], 20⟩

end PEqualNP.Outside.L_meta_133664

open PEqualNP.Outside.L_meta_133664 in
theorem PEqualNP.Outside.L_meta_133664 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495589 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
