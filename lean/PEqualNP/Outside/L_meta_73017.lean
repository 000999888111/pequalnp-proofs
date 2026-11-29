import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73017

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.or, [14, 12]⟩,
    ⟨GateOp.and, [16, 13]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [5, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_73017

open PEqualNP.Outside.L_meta_73017 in
theorem PEqualNP.Outside.L_meta_73017 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658211 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
