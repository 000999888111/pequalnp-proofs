import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72537

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [2, 18]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72537

theorem PEqualNP.Outside.L_meta_72537 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495458 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72537.C0, PEqualNP.Outside.L_meta_72537.ok0, by decide, by decide, by decide +kernel⟩
