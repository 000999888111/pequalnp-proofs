import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75255
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [14, 19]⟩, ⟨GateOp.or, [5, 20]⟩, ⟨GateOp.or, [4, 21]⟩], 22⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_75255

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_75255 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213923 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_75255.witness, PEqualNP.Outside.L_meta_75255.fit, by decide +kernel, by decide, by decide +kernel⟩
