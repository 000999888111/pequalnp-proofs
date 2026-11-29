import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72525

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [16, 4]⟩, ⟨GateOp.and, [15, 19]⟩, ⟨GateOp.or, [18, 20]⟩], 21⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72525

theorem PEqualNP.Outside.L_meta_72525 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494787 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72525.C0, PEqualNP.Outside.L_meta_72525.ok0, by decide, by decide, by decide +kernel⟩
