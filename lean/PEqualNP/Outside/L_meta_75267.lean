import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75267
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [9, 7]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [16, 14]⟩], 17⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_75267

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_75267 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33274979 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_75267.witness, PEqualNP.Outside.L_meta_75267.fit, by decide +kernel, by decide, by decide +kernel⟩
