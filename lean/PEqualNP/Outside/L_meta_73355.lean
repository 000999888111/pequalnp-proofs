import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73355

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [2, 12]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [19, 13]⟩,
    ⟨GateOp.or, [20, 16]⟩,
    ⟨GateOp.or, [21, 18]⟩], 22⟩

end PEqualNP.Outside.L_meta_73355

open PEqualNP.Outside.L_meta_73355 in
theorem PEqualNP.Outside.L_meta_73355 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24611905 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
