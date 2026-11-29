import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69210

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.or, [18, 11]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.or, [22, 10]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_69210

open PEqualNP.Outside.L_meta_69210 in
theorem PEqualNP.Outside.L_meta_69210 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17673729159 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
