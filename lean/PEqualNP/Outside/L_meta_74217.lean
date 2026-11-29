import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74217

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [10, 13]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [21, 8]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.or, [14, 18]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_74217

open PEqualNP.Outside.L_meta_74217 in
theorem PEqualNP.Outside.L_meta_74217 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106223 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
