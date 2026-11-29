import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69632

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.and, [16, 10]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.and, [5, 19]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [21, 6]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_69632

open PEqualNP.Outside.L_meta_69632 in
theorem PEqualNP.Outside.L_meta_69632 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41752265793 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
