import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79914

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [11, 3]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.and, [19, 12]⟩, ⟨GateOp.and, [22, 14]⟩, ⟨GateOp.and, [21, 18]⟩, ⟨GateOp.or, [24, 23]⟩, ⟨GateOp.or, [26, 25]⟩], 27⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_79914

theorem PEqualNP.Outside.L_meta_79914 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64745785508 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79914.C0, PEqualNP.Outside.L_meta_79914.ok0, by decide, by decide, by decide +kernel⟩
