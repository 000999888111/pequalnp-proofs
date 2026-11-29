import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80734

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [21, 7]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.and, [0, 23]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [3, 25]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [27, 7]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 26]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80734

open PEqualNP.Outside.L_meta_80734 in
theorem PEqualNP.Outside.L_meta_80734 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12854533975 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
