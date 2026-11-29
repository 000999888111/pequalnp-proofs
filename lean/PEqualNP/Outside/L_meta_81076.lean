import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81076

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [18, 13]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.and, [5, 19]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_81076

open PEqualNP.Outside.L_meta_81076 in
theorem PEqualNP.Outside.L_meta_81076 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48751446130 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
