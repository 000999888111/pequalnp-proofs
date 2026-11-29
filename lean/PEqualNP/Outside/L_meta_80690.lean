import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80690

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [21, 4]⟩,
    ⟨GateOp.and, [22, 9]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.or, [24, 1]⟩,
    ⟨GateOp.and, [25, 10]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.or, [14, 18]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 26]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80690

open PEqualNP.Outside.L_meta_80690 in
theorem PEqualNP.Outside.L_meta_80690 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16057857558 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
