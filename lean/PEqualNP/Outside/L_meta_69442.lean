import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69442

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [18, 1]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [20, 8]⟩,
    ⟨GateOp.and, [19, 21]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [23, 6]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [17, 22]⟩,
    ⟨GateOp.or, [26, 24]⟩,
    ⟨GateOp.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_69442

open PEqualNP.Outside.L_meta_69442 in
theorem PEqualNP.Outside.L_meta_69442 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57807740343 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
