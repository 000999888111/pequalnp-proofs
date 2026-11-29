import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72561

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [15, 19]⟩, ⟨GateOp.or, [18, 20]⟩], 21⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72561

theorem PEqualNP.Outside.L_meta_72561 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495587 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72561.C0, PEqualNP.Outside.L_meta_72561.ok0, by decide, by decide, by decide +kernel⟩
