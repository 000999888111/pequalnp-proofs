import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70904

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.and, [2, 22]⟩, ⟨GateOp.or, [1, 19]⟩, ⟨GateOp.or, [0, 24]⟩, ⟨GateOp.or, [26, 8]⟩, ⟨GateOp.or, [23, 17]⟩, ⟨GateOp.or, [17, 24]⟩, ⟨GateOp.and, [20, 18]⟩, ⟨GateOp.and, [25, 22]⟩, ⟨GateOp.or, [31, 30]⟩, ⟨GateOp.and, [21, 28]⟩, ⟨GateOp.or, [33, 32]⟩], 34⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70904

theorem PEqualNP.Outside.L_meta_70904 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61389487418 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70904.C0, PEqualNP.Outside.L_meta_70904.ok0, by decide, by decide, by decide +kernel⟩
