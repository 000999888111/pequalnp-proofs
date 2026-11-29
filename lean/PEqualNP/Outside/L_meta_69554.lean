import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69554

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [17, 0]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [24, 18]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_69554

open PEqualNP.Outside.L_meta_69554 in
theorem PEqualNP.Outside.L_meta_69554 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50678728954 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
