import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62140

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [1, 20]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_62140

open PEqualNP.Outside.L_meta_62140 in
theorem PEqualNP.Outside.L_meta_62140 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63233496409 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
