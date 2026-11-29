import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66686

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [14, 12]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.or, [7, 13]⟩,
    ⟨GateOp.or, [8, 13]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.and, [3, 12]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.and, [5, 18]⟩,
    ⟨GateOp.or, [19, 1]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_66686

open PEqualNP.Outside.L_meta_66686 in
theorem PEqualNP.Outside.L_meta_66686 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56674803671 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
