import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61880
open PEqualNP.CircuitLowerBounds

/-- 5 gates; output wire 14 (wires 0 to 4 are the rows, 5 to 9 the columns, gate t writes wire 10 + t),
replayed on the 25 inputs with one row and one column on. -/
def circ : Circuit := ⟨[⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [10, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_61880

theorem PEqualNP.Outside.L_meta_61880 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4329603 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_61880.circ, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_61880.circ]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
