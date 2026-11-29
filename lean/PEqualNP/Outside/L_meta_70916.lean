import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70916

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [15, 2]⟩, ⟨GateOp.or, [16, 4]⟩, ⟨GateOp.or, [19, 8]⟩, ⟨GateOp.and, [18, 6]⟩, ⟨GateOp.and, [21, 13]⟩, ⟨GateOp.and, [7, 19]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [17, 25]⟩, ⟨GateOp.or, [22, 24]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [19, 26]⟩, ⟨GateOp.and, [20, 26]⟩, ⟨GateOp.or, [31, 23]⟩, ⟨GateOp.or, [32, 27]⟩], 33⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70916

theorem PEqualNP.Outside.L_meta_70916 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19118598741 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70916.C0, PEqualNP.Outside.L_meta_70916.ok0, by decide, by decide, by decide +kernel⟩
