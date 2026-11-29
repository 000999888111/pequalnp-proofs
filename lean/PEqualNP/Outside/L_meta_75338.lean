import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75338
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.or, [14, 17]⟩], 18⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_75338

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_75338 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33533159 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_75338.witness, PEqualNP.Outside.L_meta_75338.fit, by decide +kernel, by decide, by decide +kernel⟩
