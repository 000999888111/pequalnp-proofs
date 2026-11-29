import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72515

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.and, [12, 17]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.and, [15, 19]⟩, ⟨GateOp.or, [18, 20]⟩], 21⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72515

theorem PEqualNP.Outside.L_meta_72515 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494757 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72515.C0, PEqualNP.Outside.L_meta_72515.ok0, by decide, by decide, by decide +kernel⟩
