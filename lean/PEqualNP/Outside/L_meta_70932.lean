import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70932

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [17, 6]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.and, [5, 20]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [6, 20]⟩, ⟨GateOp.or, [6, 16]⟩, ⟨GateOp.or, [13, 25]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.and, [23, 21]⟩, ⟨GateOp.and, [27, 26]⟩, ⟨GateOp.or, [28, 29]⟩, ⟨GateOp.or, [22, 30]⟩, ⟨GateOp.or, [19, 31]⟩], 32⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70932

theorem PEqualNP.Outside.L_meta_70932 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27509147918 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70932.C0, PEqualNP.Outside.L_meta_70932.ok0, by decide, by decide, by decide +kernel⟩
