import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67864

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [19, 8]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [23, 8]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [26, 17]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_67864

open PEqualNP.Outside.L_meta_67864 in
theorem PEqualNP.Outside.L_meta_67864 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32875861520 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
