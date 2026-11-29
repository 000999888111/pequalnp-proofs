import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75358
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.or, [14, 17]⟩], 18⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_75358

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_75358 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541743 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_75358.witness, PEqualNP.Outside.L_meta_75358.fit, by decide +kernel, by decide, by decide +kernel⟩
