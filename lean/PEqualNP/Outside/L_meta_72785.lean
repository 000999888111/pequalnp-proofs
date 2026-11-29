import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72785

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.and, [6, 15]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [11, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72785

theorem PEqualNP.Outside.L_meta_72785 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563437 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72785.C0, PEqualNP.Outside.L_meta_72785.ok0, by decide, by decide, by decide +kernel⟩
