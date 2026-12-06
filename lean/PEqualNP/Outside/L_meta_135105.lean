import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135105

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [10, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem ok0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rb0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  intro j hj
  have hj13 : j < 13 := by simpa [C0] using hj
  interval_cases j <;>
    simp [C0, PEqualNP.MetaComplexity.NestedCover.gateAt]

end PEqualNP.Outside.L_meta_135105

theorem PEqualNP.Outside.L_meta_135105 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065733 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_135105.C0, PEqualNP.Outside.L_meta_135105.ok0, PEqualNP.Outside.L_meta_135105.rb0, by decide, by decide +kernel⟩
