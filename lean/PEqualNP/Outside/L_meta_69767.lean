import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69767

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [10, 5]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [3, 12]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [4, 14]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_69767

open PEqualNP.Outside.L_meta_69767 in
theorem PEqualNP.Outside.L_meta_69767 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7439392 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
