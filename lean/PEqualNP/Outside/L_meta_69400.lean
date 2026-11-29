import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69400

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.or, [18, 4]⟩,
    ⟨GateOp.and, [19, 10]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [21, 2]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [6, 14]⟩,
    ⟨GateOp.or, [24, 16]⟩,
    ⟨GateOp.or, [25, 17]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_69400

open PEqualNP.Outside.L_meta_69400 in
theorem PEqualNP.Outside.L_meta_69400 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4051644533 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
