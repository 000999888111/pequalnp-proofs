import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66228

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [14, 0]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.or, [19, 5]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [23, 3]⟩,
    ⟨GateOp.and, [24, 10]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_66228

open PEqualNP.Outside.L_meta_66228 in
theorem PEqualNP.Outside.L_meta_66228 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5206649796 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
