import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66226

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_66226

open PEqualNP.Outside.L_meta_66226 in
theorem PEqualNP.Outside.L_meta_66226 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5719805365 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
