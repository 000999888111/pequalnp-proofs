import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70920

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [4, 1]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.or, [14, 14]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.or, [8, 18]⟩, ⟨GateOp.and, [22, 23]⟩, ⟨GateOp.or, [20, 12]⟩, ⟨GateOp.or, [23, 22]⟩, ⟨GateOp.or, [20, 2]⟩, ⟨GateOp.and, [7, 27]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [17, 29]⟩, ⟨GateOp.and, [25, 26]⟩, ⟨GateOp.or, [30, 31]⟩], 32⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70920

theorem PEqualNP.Outside.L_meta_70920 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56256050245 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70920.C0, PEqualNP.Outside.L_meta_70920.ok0, by decide, by decide, by decide +kernel⟩
