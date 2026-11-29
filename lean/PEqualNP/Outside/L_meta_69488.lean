import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69488

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [14, 1]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.or, [19, 4]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.and, [19, 10]⟩,
    ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [24, 18]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_69488

open PEqualNP.Outside.L_meta_69488 in
theorem PEqualNP.Outside.L_meta_69488 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61345112474 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
