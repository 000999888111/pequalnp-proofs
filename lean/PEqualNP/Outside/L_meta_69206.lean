import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69206

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [4, 24]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_69206

open PEqualNP.Outside.L_meta_69206 in
theorem PEqualNP.Outside.L_meta_69206 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54304353876 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
