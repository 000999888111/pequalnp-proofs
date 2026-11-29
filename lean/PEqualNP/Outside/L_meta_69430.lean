import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69430

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [13, 0]⟩,
    ⟨GateOp.or, [15, 5]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.and, [12, 9]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [19, 10]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [21, 4]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [24, 18]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_69430

open PEqualNP.Outside.L_meta_69430 in
theorem PEqualNP.Outside.L_meta_69430 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37229626066 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
