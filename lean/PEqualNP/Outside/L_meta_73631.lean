import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73631

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.and, [11, 13]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [14, 18]⟩,
    ⟨GateOp.or, [22, 21]⟩], 23⟩

end PEqualNP.Outside.L_meta_73631

open PEqualNP.Outside.L_meta_73631 in
theorem PEqualNP.Outside.L_meta_73631 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621419 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
