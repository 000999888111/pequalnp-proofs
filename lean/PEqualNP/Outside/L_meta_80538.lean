import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80538

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [21, 8]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [24, 8]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80538

open PEqualNP.Outside.L_meta_80538 in
theorem PEqualNP.Outside.L_meta_80538 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40055293616 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
