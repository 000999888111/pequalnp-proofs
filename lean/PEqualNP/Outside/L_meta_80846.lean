import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80846

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [17, 13]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.and, [3, 12]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.and, [5, 19]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80846

open PEqualNP.Outside.L_meta_80846 in
theorem PEqualNP.Outside.L_meta_80846 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21132110228 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
