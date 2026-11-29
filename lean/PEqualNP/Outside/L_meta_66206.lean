import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66206

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.or, [18, 1]⟩,
    ⟨GateOp.or, [22, 4]⟩,
    ⟨GateOp.and, [23, 10]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [27, 19]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_66206

open PEqualNP.Outside.L_meta_66206 in
theorem PEqualNP.Outside.L_meta_66206 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30921287412 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
