import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80120

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.or, [17, 21]⟩,
    ⟨GateOp.or, [26, 24]⟩,
    ⟨GateOp.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_80120

open PEqualNP.Outside.L_meta_80120 in
theorem PEqualNP.Outside.L_meta_80120 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25310281183 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
