import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70926

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.or, [4, 16]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [18, 12]⟩, ⟨GateOp.or, [8, 19]⟩, ⟨GateOp.or, [12, 20]⟩, ⟨GateOp.or, [17, 3]⟩, ⟨GateOp.or, [9, 24]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [22, 21]⟩, ⟨GateOp.and, [26, 27]⟩], 28⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70926

theorem PEqualNP.Outside.L_meta_70926 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42229646360 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70926.C0, PEqualNP.Outside.L_meta_70926.ok0, by decide, by decide, by decide +kernel⟩
