import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62244
open PEqualNP.CircuitLowerBounds

/-- 11 gates; output wire 20 (wires 0 to 4 are the rows, 5 to 9 the columns, gate t writes wire 10 + t),
replayed on the 25 inputs with one row and one column on. -/
def circ : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_62244

theorem PEqualNP.Outside.L_meta_62244 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7508067 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_62244.circ, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_62244.circ]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
