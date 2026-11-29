import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80214

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [4, 24]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [26, 27]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80214

open PEqualNP.Outside.L_meta_80214 in
theorem PEqualNP.Outside.L_meta_80214 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29812314775 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
