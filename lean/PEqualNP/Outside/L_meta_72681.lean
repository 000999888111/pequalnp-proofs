import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72681

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [16, 4]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [5, 18]⟩], 19⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72681

theorem PEqualNP.Outside.L_meta_72681 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559267 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72681.C0, PEqualNP.Outside.L_meta_72681.ok0, by decide, by decide, by decide +kernel⟩
