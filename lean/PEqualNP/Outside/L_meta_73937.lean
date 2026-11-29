import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73937

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [11, 7]⟩,
    ⟨GateOp.and, [12, 8]⟩,
    ⟨GateOp.and, [13, 9]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [18, 16]⟩,
    ⟨GateOp.or, [19, 17]⟩], 20⟩

end PEqualNP.Outside.L_meta_73937

open PEqualNP.Outside.L_meta_73937 in
theorem PEqualNP.Outside.L_meta_73937 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755691 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
