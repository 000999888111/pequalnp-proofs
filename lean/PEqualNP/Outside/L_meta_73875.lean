import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73875
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_73875

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_73875 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690150 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_73875.witness, PEqualNP.Outside.L_meta_73875.fit, by decide +kernel, by decide, by decide +kernel⟩
