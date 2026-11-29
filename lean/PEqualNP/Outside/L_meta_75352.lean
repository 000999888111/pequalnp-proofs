import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75352
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.or, [10, 17]⟩], 18⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_75352

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_75352 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541479 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_75352.witness, PEqualNP.Outside.L_meta_75352.fit, by decide +kernel, by decide, by decide +kernel⟩
