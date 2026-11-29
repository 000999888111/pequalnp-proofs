import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64458

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [11, 6]⟩,
    ⟨GateOp.and, [12, 7]⟩,
    ⟨GateOp.and, [13, 8]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [5, 14]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.or, [19, 16]⟩,
    ⟨GateOp.or, [20, 17]⟩], 21⟩

end PEqualNP.Outside.L_meta_64458

open PEqualNP.Outside.L_meta_64458 in
theorem PEqualNP.Outside.L_meta_64458 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18263271 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
