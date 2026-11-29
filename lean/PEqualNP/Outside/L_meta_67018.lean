import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67018

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [9, 8]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [11, 20]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [14, 22]⟩, ⟨GateOp.and, [18, 22]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [8, 24]⟩, ⟨GateOp.and, [23, 21]⟩, ⟨GateOp.or, [25, 27]⟩], 28⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_67018

theorem PEqualNP.Outside.L_meta_67018 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48550118696 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67018.C0, PEqualNP.Outside.L_meta_67018.ok0, by decide, by decide, by decide +kernel⟩
