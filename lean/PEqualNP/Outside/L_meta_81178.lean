import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81178

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [24, 9]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_81178

open PEqualNP.Outside.L_meta_81178 in
theorem PEqualNP.Outside.L_meta_81178 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8555115068 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
