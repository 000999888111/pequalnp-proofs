import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79978

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.and, [15, 2]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [19, 5]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [19, 14]⟩, ⟨GateOp.or, [13, 21]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [23, 12]⟩, ⟨GateOp.and, [18, 8]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.and, [25, 22]⟩, ⟨GateOp.and, [14, 23]⟩, ⟨GateOp.and, [20, 24]⟩, ⟨GateOp.and, [23, 18]⟩, ⟨GateOp.and, [3, 28]⟩, ⟨GateOp.or, [27, 32]⟩, ⟨GateOp.and, [31, 6]⟩, ⟨GateOp.or, [31, 28]⟩, ⟨GateOp.or, [30, 35]⟩], 36⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_79978

theorem PEqualNP.Outside.L_meta_79978 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57624423822 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79978.C0, PEqualNP.Outside.L_meta_79978.ok0, by decide, by decide, by decide +kernel⟩
