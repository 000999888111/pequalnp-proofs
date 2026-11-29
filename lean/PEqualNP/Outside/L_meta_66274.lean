import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66274

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.and, [16, 12]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.or, [19, 9]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [22, 9]⟩,
    ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_66274

open PEqualNP.Outside.L_meta_66274 in
theorem PEqualNP.Outside.L_meta_66274 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28499650730 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
