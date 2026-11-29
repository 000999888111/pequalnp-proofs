import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79908

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [18, 1]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.and, [12, 2]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.and, [20, 17]⟩, ⟨GateOp.or, [21, 3]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.and, [22, 19]⟩, ⟨GateOp.or, [23, 25]⟩, ⟨GateOp.or, [26, 27]⟩, ⟨GateOp.or, [24, 28]⟩], 29⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_79908

theorem PEqualNP.Outside.L_meta_79908 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22598890220 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79908.C0, PEqualNP.Outside.L_meta_79908.ok0, by decide, by decide, by decide +kernel⟩
