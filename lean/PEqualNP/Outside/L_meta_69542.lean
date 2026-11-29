import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69542

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [16, 12]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.and, [14, 8]⟩,
    ⟨GateOp.and, [15, 10]⟩,
    ⟨GateOp.and, [17, 11]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_69542

open PEqualNP.Outside.L_meta_69542 in
theorem PEqualNP.Outside.L_meta_69542 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54648768770 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
