import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79888

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.or, [17, 8]⟩, ⟨GateOp.or, [20, 2]⟩, ⟨GateOp.or, [13, 20]⟩, ⟨GateOp.and, [2, 19]⟩, ⟨GateOp.or, [16, 1]⟩, ⟨GateOp.and, [18, 10]⟩, ⟨GateOp.or, [21, 25]⟩, ⟨GateOp.and, [23, 27]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 25]⟩], 30⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_79888

theorem PEqualNP.Outside.L_meta_79888 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24954159047 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79888.C0, PEqualNP.Outside.L_meta_79888.ok0, by decide, by decide, by decide +kernel⟩
