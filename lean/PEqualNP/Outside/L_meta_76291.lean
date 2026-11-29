import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76291
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [8, 18]⟩, ⟨GateOp.or, [9, 19]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [6, 21]⟩, ⟨GateOp.or, [10, 22]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.and, [23, 20]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.or, [28, 26]⟩, ⟨GateOp.or, [29, 27]⟩], 30⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_76291

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_76291 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18487095099 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_76291.witness, PEqualNP.Outside.L_meta_76291.fit, by decide +kernel, by decide, by decide +kernel⟩
