import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69242

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [23, 17]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_69242

open PEqualNP.Outside.L_meta_69242 in
theorem PEqualNP.Outside.L_meta_69242 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9491722572 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
