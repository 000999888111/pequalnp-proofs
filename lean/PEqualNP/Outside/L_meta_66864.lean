import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66864

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [17, 1]⟩,
    ⟨GateOp.and, [18, 10]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [20, 4]⟩,
    ⟨GateOp.and, [21, 11]⟩,
    ⟨GateOp.or, [6, 14]⟩,
    ⟨GateOp.or, [23, 16]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_66864

open PEqualNP.Outside.L_meta_66864 in
theorem PEqualNP.Outside.L_meta_66864 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36058725847 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
