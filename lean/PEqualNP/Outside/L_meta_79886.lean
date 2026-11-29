import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79886

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.or, [3, 19]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.and, [22, 21]⟩, ⟨GateOp.and, [21, 10]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [26, 15]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [27, 25]⟩, ⟨GateOp.and, [29, 20]⟩, ⟨GateOp.or, [30, 23]⟩], 31⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_79886

theorem PEqualNP.Outside.L_meta_79886 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6798138443 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79886.C0, PEqualNP.Outside.L_meta_79886.ok0, by decide, by decide, by decide +kernel⟩
