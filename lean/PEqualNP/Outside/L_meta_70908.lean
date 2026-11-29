import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70908

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.and, [11, 6]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [9, 19]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [3, 19]⟩, ⟨GateOp.and, [17, 10]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.and, [24, 22]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.and, [26, 21]⟩, ⟨GateOp.or, [25, 8]⟩, ⟨GateOp.or, [28, 25]⟩, ⟨GateOp.and, [4, 21]⟩, ⟨GateOp.and, [17, 15]⟩, ⟨GateOp.or, [30, 32]⟩], 33⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70908

theorem PEqualNP.Outside.L_meta_70908 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50946792441 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70908.C0, PEqualNP.Outside.L_meta_70908.ok0, by decide, by decide, by decide +kernel⟩
