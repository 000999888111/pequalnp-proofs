import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73519

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.or, [11, 3]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [16, 6]⟩,
    ⟨GateOp.and, [15, 17]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.or, [14, 18]⟩,
    ⟨GateOp.or, [21, 20]⟩], 22⟩

end PEqualNP.Outside.L_meta_73519

open PEqualNP.Outside.L_meta_73519 in
theorem PEqualNP.Outside.L_meta_73519 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620197 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
