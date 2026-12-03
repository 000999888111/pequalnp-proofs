import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133670

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.or, [2, 14]⟩,
    ⟨GateOp.and, [10, 15]⟩,
    ⟨GateOp.or, [5, 16]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.and, [12, 18]⟩,
    ⟨GateOp.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_133670

open PEqualNP.Outside.L_meta_133670 in
theorem PEqualNP.Outside.L_meta_133670 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495781 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
