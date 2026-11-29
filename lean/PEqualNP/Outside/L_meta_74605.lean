import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74605
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.and, [12, 7]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [6, 17]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.or, [4, 19]⟩], 20⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_74605

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_74605 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275239 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74605.witness, PEqualNP.Outside.L_meta_74605.fit, by decide +kernel, by decide, by decide +kernel⟩
