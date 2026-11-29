import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64560

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_64560

theorem PEqualNP.Outside.L_meta_64560 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293985 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64560.C0, PEqualNP.Outside.L_meta_64560.ok0, by decide, by decide, by decide +kernel⟩
