import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80720_aux

-- The circuit: wires 0 to 5 are the rows, 6 to 11 the columns; the kernel replays it on the 36 inputs
-- with one row and one column on.
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 31]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 33]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 34]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [32, 35]⟩], 36⟩

end PEqualNP.Outside.L_meta_80720_aux

theorem PEqualNP.Outside.L_meta_80720 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48492035571 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80720_aux.wit, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80720_aux.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide
  · decide +kernel
