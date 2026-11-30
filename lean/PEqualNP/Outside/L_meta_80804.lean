import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80804

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [18, 14]⟩,
    ⟨GateOp.or, [8, 13]⟩,
    ⟨GateOp.and, [0, 16]⟩,
    ⟨GateOp.and, [15, 17]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.and, [5, 20]⟩,
    ⟨GateOp.or, [21, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80804

open PEqualNP.Outside.L_meta_80804 in
theorem PEqualNP.Outside.L_meta_80804 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47923817905 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
