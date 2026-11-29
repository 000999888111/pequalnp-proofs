import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66182

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [17, 7]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.and, [16, 19]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [21, 10]⟩,
    ⟨GateOp.and, [2, 22]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [3, 24]⟩,
    ⟨GateOp.or, [21, 8]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [15, 20]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_66182

open PEqualNP.Outside.L_meta_66182 in
theorem PEqualNP.Outside.L_meta_66182 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47498101749 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
