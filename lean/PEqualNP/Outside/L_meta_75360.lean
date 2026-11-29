import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75360
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [11, 16]⟩], 17⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_75360

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_75360 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33545703 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_75360.witness, PEqualNP.Outside.L_meta_75360.fit, by decide +kernel, by decide, by decide +kernel⟩
