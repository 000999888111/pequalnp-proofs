import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71018

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [18, 13]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.or, [14, 21]⟩, ⟨GateOp.or, [3, 19]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [12, 23]⟩, ⟨GateOp.or, [25, 5]⟩, ⟨GateOp.or, [21, 25]⟩, ⟨GateOp.and, [17, 27]⟩, ⟨GateOp.and, [22, 18]⟩, ⟨GateOp.or, [13, 28]⟩, ⟨GateOp.and, [22, 16]⟩, ⟨GateOp.or, [28, 31]⟩, ⟨GateOp.and, [4, 28]⟩, ⟨GateOp.or, [28, 9]⟩, ⟨GateOp.or, [32, 20]⟩], 35⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_71018

theorem PEqualNP.Outside.L_meta_71018 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53347336644 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71018.C0, PEqualNP.Outside.L_meta_71018.ok0, by decide, by decide, by decide +kernel⟩
