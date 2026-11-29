import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72529

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.and, [10, 17]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72529

theorem PEqualNP.Outside.L_meta_72529 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494797 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72529.C0, PEqualNP.Outside.L_meta_72529.ok0, by decide, by decide, by decide +kernel⟩
