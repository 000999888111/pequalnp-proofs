import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69108

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.and, [13, 18]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.and, [4, 10]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_69108

open PEqualNP.Outside.L_meta_69108 in
theorem PEqualNP.Outside.L_meta_69108 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8959695723 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
