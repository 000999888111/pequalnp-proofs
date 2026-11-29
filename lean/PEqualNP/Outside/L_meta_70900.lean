import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70900

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [15, 0]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [17, 12]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.or, [21, 14]⟩, ⟨GateOp.and, [1, 23]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.and, [22, 24]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.or, [27, 28]⟩, ⟨GateOp.or, [20, 26]⟩, ⟨GateOp.or, [30, 29]⟩], 31⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70900

theorem PEqualNP.Outside.L_meta_70900 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44218001748 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70900.C0, PEqualNP.Outside.L_meta_70900.ok0, by decide, by decide, by decide +kernel⟩
