import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66174

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 0]⟩, ⟨GateOp.and, [11, 1]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.and, [20, 10]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [11, 3]⟩, ⟨GateOp.and, [23, 19]⟩, ⟨GateOp.or, [6, 25]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.and, [20, 27]⟩, ⟨GateOp.or, [26, 28]⟩], 29⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_66174

theorem PEqualNP.Outside.L_meta_66174 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20633632345 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_66174.C0, PEqualNP.Outside.L_meta_66174.ok0, by decide, by decide, by decide +kernel⟩
