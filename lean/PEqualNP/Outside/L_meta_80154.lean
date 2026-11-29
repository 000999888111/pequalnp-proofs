import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80154

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.or, [19, 4]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [24, 2]⟩,
    ⟨GateOp.or, [25, 4]⟩,
    ⟨GateOp.and, [26, 11]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_80154

open PEqualNP.Outside.L_meta_80154 in
theorem PEqualNP.Outside.L_meta_80154 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54365943784 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
