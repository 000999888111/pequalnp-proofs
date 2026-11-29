import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80786

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.and, [4, 15]⟩,
    ⟨GateOp.and, [18, 13]⟩,
    ⟨GateOp.and, [16, 14]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.or, [6, 17]⟩,
    ⟨GateOp.or, [20, 19]⟩,
    ⟨GateOp.and, [23, 22]⟩,
    ⟨GateOp.or, [21, 24]⟩,
    ⟨GateOp.or, [26, 25]⟩], 27⟩

end PEqualNP.Outside.L_meta_80786

open PEqualNP.Outside.L_meta_80786 in
theorem PEqualNP.Outside.L_meta_80786 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60238940269 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
