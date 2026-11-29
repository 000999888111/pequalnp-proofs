import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80230
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [4, 16]⟩, ⟨GateOp.or, [6, 18]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.and, [12, 19]⟩, ⟨GateOp.and, [17, 13]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [24, 22]⟩, ⟨GateOp.or, [25, 23]⟩], 26⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_80230

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_80230 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21548525612 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_80230.witness, PEqualNP.Outside.L_meta_80230.fit, by decide +kernel, by decide, by decide +kernel⟩
