import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61850
open PEqualNP.CircuitLowerBounds

/-- 7 gates; output wire 16 (wires 0 to 4 are the rows, 5 to 9 the columns, gate t writes wire 10 + t),
replayed on the 25 inputs with one row and one column on. -/
def circ : Circuit := ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_61850

theorem PEqualNP.Outside.L_meta_61850 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4295713 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_61850.circ, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_61850.circ]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
