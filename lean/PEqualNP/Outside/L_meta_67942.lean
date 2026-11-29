import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67942

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [16, 8]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.and, [22, 17]⟩, ⟨GateOp.or, [23, 24]⟩], 25⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_67942

theorem PEqualNP.Outside.L_meta_67942 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5057401621 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67942.C0, PEqualNP.Outside.L_meta_67942.ok0, by decide, by decide, by decide +kernel⟩
