import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133936

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_133936

open PEqualNP.Outside.L_meta_133936 in
theorem PEqualNP.Outside.L_meta_133936 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495841 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
