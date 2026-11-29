import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69614

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.and, [4, 10]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [23, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_69614

open PEqualNP.Outside.L_meta_69614 in
theorem PEqualNP.Outside.L_meta_69614 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41643557474 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
