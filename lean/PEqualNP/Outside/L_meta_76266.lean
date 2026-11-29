import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76266

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [15, 13]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [17, 12]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.and, [18, 20]⟩,
    ⟨GateOp.and, [19, 21]⟩,
    ⟨GateOp.or, [22, 23]⟩,
    ⟨GateOp.or, [26, 24]⟩,
    ⟨GateOp.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_76266

open PEqualNP.Outside.L_meta_76266 in
theorem PEqualNP.Outside.L_meta_76266 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25416779179 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
