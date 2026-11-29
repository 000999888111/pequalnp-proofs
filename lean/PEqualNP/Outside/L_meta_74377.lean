import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74377

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [17, 16]⟩,
    ⟨GateOp.or, [18, 4]⟩], 19⟩

end PEqualNP.Outside.L_meta_74377

open PEqualNP.Outside.L_meta_74377 in
theorem PEqualNP.Outside.L_meta_74377 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32810211 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
