import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81078
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [1, 17]⟩, ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.and, [12, 19]⟩, ⟨GateOp.and, [14, 7]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [24, 22]⟩, ⟨GateOp.or, [25, 23]⟩], 26⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_81078

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_81078 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2307936689 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_81078.witness, PEqualNP.Outside.L_meta_81078.fit, by decide +kernel, by decide, by decide +kernel⟩
