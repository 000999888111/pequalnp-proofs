import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76289

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [17, 12]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [21, 8]⟩,
    ⟨GateOp.or, [22, 9]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [25, 18]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_76289

open PEqualNP.Outside.L_meta_76289 in
theorem PEqualNP.Outside.L_meta_76289 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11496367374 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
