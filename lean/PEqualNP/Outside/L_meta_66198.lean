import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66198

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [18, 5]⟩,
    ⟨GateOp.or, [14, 6]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [22, 3]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [23, 24]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [17, 21]⟩,
    ⟨GateOp.or, [27, 25]⟩,
    ⟨GateOp.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_66198

open PEqualNP.Outside.L_meta_66198 in
theorem PEqualNP.Outside.L_meta_66198 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42937806063 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
