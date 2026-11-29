import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72963
open PEqualNP.CircuitLowerBounds

/-- 14 gates; output wire 23 (wires 0 to 4 are the rows, 5 to 9 the columns, gate t writes wire 10 + t),
replayed on the 25 inputs with one row and one column on. -/
def circ : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [11, 16]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.and, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_72963

theorem PEqualNP.Outside.L_meta_72963 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21646821 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_72963.circ, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_72963.circ]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
