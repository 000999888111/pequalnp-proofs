import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76295
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [3, 18]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.and, [17, 6]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.and, [19, 7]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.or, [26, 23]⟩, ⟨GateOp.or, [27, 24]⟩], 28⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_76295

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_76295 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46339513218 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_76295.witness, PEqualNP.Outside.L_meta_76295.fit, by decide +kernel, by decide, by decide +kernel⟩
