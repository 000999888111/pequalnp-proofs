import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66176

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [21, 4]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [24, 7]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_66176

open PEqualNP.Outside.L_meta_66176 in
theorem PEqualNP.Outside.L_meta_66176 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65773820845 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
