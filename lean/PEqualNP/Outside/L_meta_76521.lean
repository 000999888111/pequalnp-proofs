import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76521

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [6, 14]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.or, [7, 13]⟩,
    ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.and, [5, 18]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_76521

open PEqualNP.Outside.L_meta_76521 in
theorem PEqualNP.Outside.L_meta_76521 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41574713725 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
