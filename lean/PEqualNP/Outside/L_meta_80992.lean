import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80992

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.or, [6, 13]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.and, [5, 21]⟩,
    ⟨GateOp.or, [22, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 26]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80992

open PEqualNP.Outside.L_meta_80992 in
theorem PEqualNP.Outside.L_meta_80992 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30380083822 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
