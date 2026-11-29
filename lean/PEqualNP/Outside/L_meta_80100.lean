import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80100

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [21, 3]⟩,
    ⟨GateOp.and, [22, 7]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [24, 11]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_80100

open PEqualNP.Outside.L_meta_80100 in
theorem PEqualNP.Outside.L_meta_80100 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28863070365 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
