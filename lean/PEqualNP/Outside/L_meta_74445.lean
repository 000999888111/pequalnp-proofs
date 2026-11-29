import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74445
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [13, 7]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.or, [17, 15]⟩], 18⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_74445

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_74445 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33008871 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74445.witness, PEqualNP.Outside.L_meta_74445.fit, by decide +kernel, by decide, by decide +kernel⟩
