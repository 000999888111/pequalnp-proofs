import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79916

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.or, [1, 17]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [22, 14]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.and, [5, 9]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [9, 20]⟩, ⟨GateOp.and, [24, 23]⟩, ⟨GateOp.or, [28, 20]⟩], 29⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_79916

theorem PEqualNP.Outside.L_meta_79916 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16372544360 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79916.C0, PEqualNP.Outside.L_meta_79916.ok0, by decide, by decide, by decide +kernel⟩
