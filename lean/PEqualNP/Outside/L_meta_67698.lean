import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67698

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.and, [13, 20]⟩, ⟨GateOp.or, [21, 19]⟩, ⟨GateOp.and, [16, 12]⟩, ⟨GateOp.and, [18, 22]⟩, ⟨GateOp.or, [23, 24]⟩], 25⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_67698

theorem PEqualNP.Outside.L_meta_67698 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19989399696 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67698.C0, PEqualNP.Outside.L_meta_67698.ok0, by decide, by decide, by decide +kernel⟩
