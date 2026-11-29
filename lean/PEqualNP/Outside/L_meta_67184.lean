import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67184

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.and, [2, 10]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_67184

open PEqualNP.Outside.L_meta_67184 in
theorem PEqualNP.Outside.L_meta_67184 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37062828079 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
