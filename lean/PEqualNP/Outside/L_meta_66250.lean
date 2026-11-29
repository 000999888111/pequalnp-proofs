import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66250

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.and, [15, 6]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.or, [23, 3]⟩,
    ⟨GateOp.or, [24, 5]⟩,
    ⟨GateOp.and, [25, 10]⟩,
    ⟨GateOp.or, [16, 18]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 26]⟩,
    ⟨GateOp.or, [30, 11]⟩], 31⟩

end PEqualNP.Outside.L_meta_66250

open PEqualNP.Outside.L_meta_66250 in
theorem PEqualNP.Outside.L_meta_66250 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60897582331 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
