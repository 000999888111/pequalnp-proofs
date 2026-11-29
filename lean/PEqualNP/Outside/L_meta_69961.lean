import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69961
open PEqualNP.CircuitLowerBounds

/-- 10 gates; output wire 19 (wires 0 to 4 are the rows, 5 to 9 the columns, gate t writes wire 10 + t),
replayed on the 25 inputs with one row and one column on. -/
def circ : Circuit := ⟨[⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [10, 16]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_69961

theorem PEqualNP.Outside.L_meta_69961 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640067 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69961.circ, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_69961.circ]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
