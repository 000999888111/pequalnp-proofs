import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67550

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.or, [20, 5]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [24, 16]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_67550

open PEqualNP.Outside.L_meta_67550 in
theorem PEqualNP.Outside.L_meta_67550 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61170450997 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
