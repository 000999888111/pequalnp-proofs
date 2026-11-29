import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80458

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 3]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.and, [7, 0]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.or, [16, 8]⟩,
    ⟨GateOp.or, [5, 15]⟩,
    ⟨GateOp.or, [13, 18]⟩,
    ⟨GateOp.or, [13, 12]⟩,
    ⟨GateOp.and, [19, 12]⟩,
    ⟨GateOp.and, [17, 20]⟩,
    ⟨GateOp.or, [22, 21]⟩,
    ⟨GateOp.and, [1, 18]⟩,
    ⟨GateOp.or, [24, 23]⟩,
    ⟨GateOp.or, [14, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_80458

open PEqualNP.Outside.L_meta_80458 in
theorem PEqualNP.Outside.L_meta_80458 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9006925954 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
