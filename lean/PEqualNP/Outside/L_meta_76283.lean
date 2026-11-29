import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76283

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [18, 4]⟩,
    ⟨GateOp.and, [19, 11]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [0, 21]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.and, [23, 6]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_76283

open PEqualNP.Outside.L_meta_76283 in
theorem PEqualNP.Outside.L_meta_76283 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35977134994 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
