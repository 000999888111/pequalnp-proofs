import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67174

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [24, 7]⟩,
    ⟨GateOp.and, [23, 25]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [3, 27]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [29, 22]⟩,
    ⟨GateOp.or, [30, 26]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_67174

open PEqualNP.Outside.L_meta_67174 in
theorem PEqualNP.Outside.L_meta_67174 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55611713222 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
