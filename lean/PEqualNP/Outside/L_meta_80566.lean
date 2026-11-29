import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80566

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.and, [4, 10]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_80566

open PEqualNP.Outside.L_meta_80566 in
theorem PEqualNP.Outside.L_meta_80566 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10160997573 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
