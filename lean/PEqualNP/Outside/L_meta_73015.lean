import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73015

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.and, [16, 12]⟩,
    ⟨GateOp.or, [18, 5]⟩,
    ⟨GateOp.and, [17, 15]⟩,
    ⟨GateOp.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_73015

open PEqualNP.Outside.L_meta_73015 in
theorem PEqualNP.Outside.L_meta_73015 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658147 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
