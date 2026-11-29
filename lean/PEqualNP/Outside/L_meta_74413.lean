import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74413

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [17, 16]⟩,
    ⟨GateOp.or, [18, 4]⟩], 19⟩

end PEqualNP.Outside.L_meta_74413

open PEqualNP.Outside.L_meta_74413 in
theorem PEqualNP.Outside.L_meta_74413 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33000545 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
