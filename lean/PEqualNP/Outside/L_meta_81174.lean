import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81174

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.and, [2, 20]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [3, 22]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [18, 6]⟩,
    ⟨GateOp.and, [5, 25]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_81174

open PEqualNP.Outside.L_meta_81174 in
theorem PEqualNP.Outside.L_meta_81174 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46315072039 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
