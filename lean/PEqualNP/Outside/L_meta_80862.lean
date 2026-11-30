import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80862

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [20, 10]⟩,
    ⟨GateOp.or, [14, 1]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [12, 17]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_80862

open PEqualNP.Outside.L_meta_80862 in
theorem PEqualNP.Outside.L_meta_80862 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45167144042 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
