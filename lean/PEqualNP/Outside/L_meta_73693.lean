import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73693

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [20, 6]⟩,
    ⟨GateOp.or, [21, 7]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [24, 17]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_73693

open PEqualNP.Outside.L_meta_73693 in
theorem PEqualNP.Outside.L_meta_73693 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24623531 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
