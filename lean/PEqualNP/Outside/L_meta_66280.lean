import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66280

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [15, 5]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [18, 4]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [18, 2]⟩,
    ⟨GateOp.and, [23, 10]⟩,
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_66280

open PEqualNP.Outside.L_meta_66280 in
theorem PEqualNP.Outside.L_meta_66280 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32477614219 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
