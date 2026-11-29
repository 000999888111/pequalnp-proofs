import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81180
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [1, 18]⟩, ⟨GateOp.or, [3, 19]⟩, ⟨GateOp.or, [4, 20]⟩, ⟨GateOp.or, [7, 21]⟩, ⟨GateOp.and, [3, 15]⟩, ⟨GateOp.and, [22, 12]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [26, 25]⟩], 27⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_81180

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_81180 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16380445745 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_81180.witness, PEqualNP.Outside.L_meta_81180.fit, by decide +kernel, by decide, by decide +kernel⟩
