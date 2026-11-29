import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74191

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [11, 2]⟩,
    ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.and, [13, 8]⟩,
    ⟨GateOp.and, [14, 9]⟩,
    ⟨GateOp.or, [5, 16]⟩,
    ⟨GateOp.or, [19, 17]⟩,
    ⟨GateOp.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_74191

open PEqualNP.Outside.L_meta_74191 in
theorem PEqualNP.Outside.L_meta_74191 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057639 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
