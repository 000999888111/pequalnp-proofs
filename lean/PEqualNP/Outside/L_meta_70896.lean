import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70896

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.and, [10, 2]⟩, ⟨GateOp.and, [21, 14]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.or, [19, 22]⟩, ⟨GateOp.or, [23, 25]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.and, [13, 26]⟩, ⟨GateOp.and, [18, 25]⟩, ⟨GateOp.or, [26, 24]⟩, ⟨GateOp.and, [31, 28]⟩, ⟨GateOp.or, [27, 32]⟩], 33⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70896

theorem PEqualNP.Outside.L_meta_70896 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37761261647 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70896.C0, PEqualNP.Outside.L_meta_70896.ok0, by decide, by decide, by decide +kernel⟩
