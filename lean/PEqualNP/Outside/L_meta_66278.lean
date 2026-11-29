import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66278

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.or, [11, 1]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [9, 3]⟩,
    ⟨GateOp.or, [16, 14]⟩,
    ⟨GateOp.and, [18, 17]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.or, [21, 20]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [24, 5]⟩,
    ⟨GateOp.or, [23, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_66278

open PEqualNP.Outside.L_meta_66278 in
theorem PEqualNP.Outside.L_meta_66278 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53831143528 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
