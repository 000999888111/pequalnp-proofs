import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67756

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [19, 18]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.and, [14, 21]⟩, ⟨GateOp.or, [3, 22]⟩, ⟨GateOp.and, [20, 16]⟩, ⟨GateOp.or, [23, 24]⟩], 25⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_67756

theorem PEqualNP.Outside.L_meta_67756 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66622314878 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67756.C0, PEqualNP.Outside.L_meta_67756.ok0, by decide, by decide, by decide +kernel⟩
