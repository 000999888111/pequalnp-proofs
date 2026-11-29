import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66236

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [19, 1]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.and, [22, 9]⟩,
    ⟨GateOp.and, [4, 10]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_66236

open PEqualNP.Outside.L_meta_66236 in
theorem PEqualNP.Outside.L_meta_66236 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40142516494 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
