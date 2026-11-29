import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61876
open PEqualNP.CircuitLowerBounds

/-- 7 gates; output wire 16 (wires 0 to 4 are the rows, 5 to 9 the columns, gate t writes wire 10 + t),
replayed on the 25 inputs with one row and one column on. -/
def circ : Circuit := ⟨[⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.and, [5, 11]⟩, ⟨GateOp.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_61876

theorem PEqualNP.Outside.L_meta_61876 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4329569 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_61876.circ, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_61876.circ]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
