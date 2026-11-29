import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75362
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.not, [2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.and, [15, 9]⟩, ⟨GateOp.and, [16, 12]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [20, 19]⟩], 21⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_75362

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_75362 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33545707 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_75362.witness, PEqualNP.Outside.L_meta_75362.fit, by decide +kernel, by decide, by decide +kernel⟩
