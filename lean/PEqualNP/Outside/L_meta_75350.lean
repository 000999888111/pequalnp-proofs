import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75350
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.not, [9]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [10, 11]⟩], 12⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_75350

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_75350 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33537519 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_75350.witness, PEqualNP.Outside.L_meta_75350.fit, by decide +kernel, by decide, by decide +kernel⟩
