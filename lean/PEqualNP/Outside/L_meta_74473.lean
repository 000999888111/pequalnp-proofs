import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74473

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.or, [19, 17]⟩,
    ⟨GateOp.or, [20, 4]⟩], 21⟩

end PEqualNP.Outside.L_meta_74473

open PEqualNP.Outside.L_meta_74473 in
theorem PEqualNP.Outside.L_meta_74473 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072355 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
