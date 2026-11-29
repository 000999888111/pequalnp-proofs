import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69314

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [18, 12]⟩,
    ⟨GateOp.and, [0, 16]⟩,
    ⟨GateOp.and, [14, 17]⟩,
    ⟨GateOp.and, [15, 19]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩,
    ⟨GateOp.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_69314

open PEqualNP.Outside.L_meta_69314 in
theorem PEqualNP.Outside.L_meta_69314 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61319114122 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
