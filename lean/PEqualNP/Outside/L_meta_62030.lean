import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62030

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [18, 14]⟩, ⟨GateOp.or, [17, 8]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [20, 4]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [22, 15]⟩, ⟨GateOp.and, [21, 24]⟩, ⟨GateOp.or, [23, 25]⟩, ⟨GateOp.or, [26, 19]⟩], 27⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_62030

theorem PEqualNP.Outside.L_meta_62030 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27179881614 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62030.C0, PEqualNP.Outside.L_meta_62030.ok0, by decide, by decide, by decide +kernel⟩
