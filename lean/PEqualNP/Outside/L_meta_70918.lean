import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70918

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [18, 5]⟩, ⟨GateOp.or, [7, 17]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.or, [8, 16]⟩, ⟨GateOp.or, [19, 10]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.and, [23, 20]⟩, ⟨GateOp.or, [22, 26]⟩, ⟨GateOp.and, [25, 24]⟩, ⟨GateOp.or, [0, 19]⟩, ⟨GateOp.and, [26, 23]⟩, ⟨GateOp.or, [13, 13]⟩, ⟨GateOp.or, [11, 29]⟩, ⟨GateOp.and, [28, 29]⟩, ⟨GateOp.or, [26, 33]⟩], 34⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70918

theorem PEqualNP.Outside.L_meta_70918 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27875982128 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70918.C0, PEqualNP.Outside.L_meta_70918.ok0, by decide, by decide, by decide +kernel⟩
