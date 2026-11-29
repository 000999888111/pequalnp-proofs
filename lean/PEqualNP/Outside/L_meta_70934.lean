import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70934

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [8, 5]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.and, [13, 13]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [20, 4]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.or, [22, 16]⟩, ⟨GateOp.and, [16, 24]⟩, ⟨GateOp.or, [26, 23]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.and, [27, 28]⟩], 29⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70934

theorem PEqualNP.Outside.L_meta_70934 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23156999392 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70934.C0, PEqualNP.Outside.L_meta_70934.ok0, by decide, by decide, by decide +kernel⟩
