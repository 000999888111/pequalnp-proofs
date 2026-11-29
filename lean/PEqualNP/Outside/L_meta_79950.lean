import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79950

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [19, 2]⟩, ⟨GateOp.or, [5, 22]⟩, ⟨GateOp.and, [23, 21]⟩, ⟨GateOp.and, [18, 15]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [25, 24]⟩, ⟨GateOp.and, [20, 13]⟩, ⟨GateOp.and, [23, 12]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [27, 28]⟩], 31⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_79950

theorem PEqualNP.Outside.L_meta_79950 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9081301279 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79950.C0, PEqualNP.Outside.L_meta_79950.ok0, by decide, by decide, by decide +kernel⟩
