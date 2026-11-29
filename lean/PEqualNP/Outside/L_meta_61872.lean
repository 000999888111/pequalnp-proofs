import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61872
open PEqualNP.CircuitLowerBounds

/-- 6 gates; output wire 15 (wires 0 to 4 are the rows, 5 to 9 the columns, gate t writes wire 10 + t),
replayed on the 25 inputs with one row and one column on. -/
def circ : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [13, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_61872

theorem PEqualNP.Outside.L_meta_61872 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4328547 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_61872.circ, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_61872.circ]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
