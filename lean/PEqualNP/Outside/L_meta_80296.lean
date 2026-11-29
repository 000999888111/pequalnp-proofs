import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80296

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.and, [0, 16]⟩,
    ⟨GateOp.and, [14, 17]⟩,
    ⟨GateOp.and, [5, 19]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩,
    ⟨GateOp.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_80296

open PEqualNP.Outside.L_meta_80296 in
theorem PEqualNP.Outside.L_meta_80296 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30789077511 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
