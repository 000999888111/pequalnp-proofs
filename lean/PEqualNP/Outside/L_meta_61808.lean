import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61808
open PEqualNP.CircuitLowerBounds

/-- 3 gates; output wire 12 (wires 0 to 4 are the rows, 5 to 9 the columns, gate t writes wire 10 + t),
replayed on the 25 inputs with one row and one column on. -/
def circ : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [5, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_61808

theorem PEqualNP.Outside.L_meta_61808 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3245089 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_61808.circ, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_61808.circ]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
