import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74535

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [14, 9]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [17, 15]⟩,
    ⟨GateOp.or, [18, 16]⟩], 19⟩

end PEqualNP.Outside.L_meta_74535

open PEqualNP.Outside.L_meta_74535 in
theorem PEqualNP.Outside.L_meta_74535 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144035 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
