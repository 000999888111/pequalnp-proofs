import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69240

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [21, 9]⟩,
    ⟨GateOp.and, [20, 22]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [24, 7]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_69240

open PEqualNP.Outside.L_meta_69240 in
theorem PEqualNP.Outside.L_meta_69240 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66243064642 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
