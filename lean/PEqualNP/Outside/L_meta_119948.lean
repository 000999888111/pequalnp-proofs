import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119948

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [2, 13]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [5, 14]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.and, [15, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_119948

open PEqualNP.Outside.L_meta_119948 in
theorem PEqualNP.Outside.L_meta_119948 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18127938 (5 * i.val + j.val)) C) := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
