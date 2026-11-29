import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74207
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 18]⟩, ⟨GateOp.or, [8, 19]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [20, 17]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [25, 23]⟩, ⟨GateOp.or, [26, 24]⟩], 27⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_74207

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_74207 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106211 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74207.witness, PEqualNP.Outside.L_meta_74207.fit, by decide +kernel, by decide, by decide +kernel⟩
