import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69208

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [14, 5]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [21, 2]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.or, [21, 1]⟩,
    ⟨GateOp.or, [24, 3]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [27, 18]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_69208

open PEqualNP.Outside.L_meta_69208 in
theorem PEqualNP.Outside.L_meta_69208 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3065084912 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
