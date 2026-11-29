import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66216

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.or, [19, 1]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [25, 18]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_66216

open PEqualNP.Outside.L_meta_66216 in
theorem PEqualNP.Outside.L_meta_66216 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66103784984 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
