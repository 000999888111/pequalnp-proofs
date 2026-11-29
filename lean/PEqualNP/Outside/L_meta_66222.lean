import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66222

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [3, 24]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_66222

open PEqualNP.Outside.L_meta_66222 in
theorem PEqualNP.Outside.L_meta_66222 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66195246038 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
