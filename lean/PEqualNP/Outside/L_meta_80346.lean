import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80346

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [14, 5]⟩,
    ⟨GateOp.or, [1, 12]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.and, [15, 6]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.and, [18, 10]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80346

open PEqualNP.Outside.L_meta_80346 in
theorem PEqualNP.Outside.L_meta_80346 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19023446394 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
