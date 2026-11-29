import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72527

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [17, 20]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72527

theorem PEqualNP.Outside.L_meta_72527 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494791 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72527.C0, PEqualNP.Outside.L_meta_72527.ok0, by decide, by decide, by decide +kernel⟩
