import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80300

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [14, 18]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.and, [16, 19]⟩,
    ⟨GateOp.and, [17, 11]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩,
    ⟨GateOp.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_80300

open PEqualNP.Outside.L_meta_80300 in
theorem PEqualNP.Outside.L_meta_80300 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38712609083 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
