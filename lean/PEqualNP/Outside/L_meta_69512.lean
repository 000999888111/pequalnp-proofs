import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69512

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [15, 1]⟩,
    ⟨GateOp.or, [18, 5]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [21, 10]⟩,
    ⟨GateOp.or, [18, 4]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [25, 17]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_69512

open PEqualNP.Outside.L_meta_69512 in
theorem PEqualNP.Outside.L_meta_69512 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10484361775 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
