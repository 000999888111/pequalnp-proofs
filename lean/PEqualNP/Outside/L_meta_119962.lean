import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119962

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [5, 16]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.and, [15, 17]⟩,
    ⟨GateOp.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_119962

open PEqualNP.Outside.L_meta_119962 in
theorem PEqualNP.Outside.L_meta_119962 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18128098 (5 * i.val + j.val)) C) := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
