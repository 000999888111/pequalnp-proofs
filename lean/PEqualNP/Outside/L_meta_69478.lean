import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69478

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [17, 5]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [22, 3]⟩,
    ⟨GateOp.and, [23, 10]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [25, 1]⟩,
    ⟨GateOp.and, [26, 11]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [28, 19]⟩,
    ⟨GateOp.or, [29, 21]⟩,
    ⟨GateOp.or, [30, 24]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_69478

open PEqualNP.Outside.L_meta_69478 in
theorem PEqualNP.Outside.L_meta_69478 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30171659424 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
