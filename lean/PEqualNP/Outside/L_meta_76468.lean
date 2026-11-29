import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76468
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.and, [16, 6]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [21, 17]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.or, [23, 19]⟩, ⟨GateOp.or, [24, 20]⟩], 25⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_76468

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_76468 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17470979775 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_76468.witness, PEqualNP.Outside.L_meta_76468.fit, by decide +kernel, by decide, by decide +kernel⟩
