import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79932

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.or, [4, 1]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [3, 18]⟩, ⟨GateOp.and, [8, 8]⟩, ⟨GateOp.or, [20, 14]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [17, 9]⟩, ⟨GateOp.and, [13, 25]⟩, ⟨GateOp.and, [21, 22]⟩, ⟨GateOp.or, [26, 27]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [24, 2]⟩, ⟨GateOp.and, [30, 23]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [14, 29]⟩, ⟨GateOp.or, [31, 28]⟩], 34⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_79932

theorem PEqualNP.Outside.L_meta_79932 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5938294397 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79932.C0, PEqualNP.Outside.L_meta_79932.ok0, by decide, by decide, by decide +kernel⟩
