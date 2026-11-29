import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81074

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.and, [14, 10]⟩,
    ⟨GateOp.or, [1, 17]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [21, 3]⟩,
    ⟨GateOp.or, [7, 19]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.or, [20, 25]⟩,
    ⟨GateOp.or, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_81074

open PEqualNP.Outside.L_meta_81074 in
theorem PEqualNP.Outside.L_meta_81074 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29248610723 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
