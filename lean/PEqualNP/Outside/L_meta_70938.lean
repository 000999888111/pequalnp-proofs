import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70938

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [16, 2]⟩, ⟨GateOp.or, [15, 7]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.or, [10, 16]⟩, ⟨GateOp.and, [1, 21]⟩, ⟨GateOp.or, [22, 20]⟩, ⟨GateOp.or, [23, 3]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.or, [18, 25]⟩, ⟨GateOp.or, [11, 24]⟩, ⟨GateOp.or, [4, 26]⟩, ⟨GateOp.and, [27, 28]⟩, ⟨GateOp.or, [22, 29]⟩], 30⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70938

theorem PEqualNP.Outside.L_meta_70938 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15787934791 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70938.C0, PEqualNP.Outside.L_meta_70938.ok0, by decide, by decide, by decide +kernel⟩
