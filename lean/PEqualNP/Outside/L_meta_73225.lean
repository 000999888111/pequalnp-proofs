import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73225
open PEqualNP.CircuitLowerBounds

/-- 14 gates; output wire 23 (wires 0 to 4 are the rows, 5 to 9 the columns, gate t writes wire 10 + t),
replayed on the 25 inputs with one row and one column on. -/
def circ : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_73225

theorem PEqualNP.Outside.L_meta_73225 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22662631 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73225.circ, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_73225.circ]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
