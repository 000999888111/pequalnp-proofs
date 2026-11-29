import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70936

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [5, 9]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [19, 16]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [6, 21]⟩, ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.and, [26, 22]⟩, ⟨GateOp.and, [24, 25]⟩, ⟨GateOp.or, [28, 10]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [29, 27]⟩], 31⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70936

theorem PEqualNP.Outside.L_meta_70936 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32588656028 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70936.C0, PEqualNP.Outside.L_meta_70936.ok0, by decide, by decide, by decide +kernel⟩
