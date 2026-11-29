import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64254

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [17, 6]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.or, [18, 4]⟩, ⟨GateOp.and, [19, 20]⟩], 21⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_64254

theorem PEqualNP.Outside.L_meta_64254 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160737 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64254.C0, PEqualNP.Outside.L_meta_64254.ok0, by decide, by decide, by decide +kernel⟩
