import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80020

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [20, 6]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_80020

open PEqualNP.Outside.L_meta_80020 in
theorem PEqualNP.Outside.L_meta_80020 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23634182638 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
