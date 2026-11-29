import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69204

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [17, 7]⟩,
    ⟨GateOp.or, [18, 14]⟩,
    ⟨GateOp.or, [19, 15]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.or, [21, 15]⟩,
    ⟨GateOp.and, [16, 20]⟩,
    ⟨GateOp.and, [23, 22]⟩], 24⟩

end PEqualNP.Outside.L_meta_69204

open PEqualNP.Outside.L_meta_69204 in
theorem PEqualNP.Outside.L_meta_69204 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16107408436 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
