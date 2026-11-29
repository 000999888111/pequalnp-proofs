import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_79928
open PEqualNP.CircuitLowerBounds
def circ : Circuit :=
  ⟨[⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.or, [17, 11]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.and, [19, 14]⟩,
    ⟨GateOp.and, [5, 15]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩
end PEqualNP.Outside.L_meta_79928
open PEqualNP.Outside.L_meta_79928 in
theorem PEqualNP.Outside.L_meta_79928 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48574710724 (6 * i.val + j.val)) C) := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
