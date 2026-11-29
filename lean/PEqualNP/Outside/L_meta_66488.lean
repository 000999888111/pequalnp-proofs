import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66488_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def circ : Circuit := ⟨[⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.or, [4, 16]⟩, ⟨GateOp.or, [18, 0]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.or, [0, 16]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [2, 21]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [20, 23]⟩, ⟨GateOp.and, [25, 22]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.and, [11, 23]⟩, ⟨GateOp.and, [24, 27]⟩, ⟨GateOp.or, [12, 26]⟩, ⟨GateOp.or, [26, 29]⟩, ⟨GateOp.and, [28, 16]⟩, ⟨GateOp.or, [28, 31]⟩], 33⟩
theorem mono : Monotone2 circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circ := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel
theorem rep : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4808238260 (6 * i.val + j.val)) circ := by decide +kernel
end PEqualNP.Outside.L_meta_66488_aux

open PEqualNP.Outside.L_meta_66488_aux in
theorem PEqualNP.Outside.L_meta_66488 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4808238260 (6 * i.val + j.val)) C) := by
  exact ⟨circ, mono, back, by decide, rep⟩
