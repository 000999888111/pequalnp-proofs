import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69144

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [20, 2]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [24, 25]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [3, 27]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 26]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_69144

open PEqualNP.Outside.L_meta_69144 in
theorem PEqualNP.Outside.L_meta_69144 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31793852011 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
