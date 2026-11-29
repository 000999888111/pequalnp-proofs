import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72553

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [3, 17]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.and, [12, 19]⟩, ⟨GateOp.and, [13, 18]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72553

theorem PEqualNP.Outside.L_meta_72553 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495557 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72553.C0, PEqualNP.Outside.L_meta_72553.ok0, by decide, by decide, by decide +kernel⟩
