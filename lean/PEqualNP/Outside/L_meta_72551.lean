import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72551

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [10, 16]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.and, [6, 14]⟩, ⟨GateOp.or, [18, 4]⟩, ⟨GateOp.and, [19, 21]⟩, ⟨GateOp.or, [20, 22]⟩], 23⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72551

theorem PEqualNP.Outside.L_meta_72551 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495555 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72551.C0, PEqualNP.Outside.L_meta_72551.ok0, by decide, by decide, by decide +kernel⟩
