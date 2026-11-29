import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79882

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [15, 7]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [16, 20]⟩, ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.and, [19, 22]⟩, ⟨GateOp.and, [13, 5]⟩, ⟨GateOp.or, [21, 23]⟩, ⟨GateOp.or, [20, 5]⟩, ⟨GateOp.or, [24, 25]⟩], 27⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_79882

theorem PEqualNP.Outside.L_meta_79882 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38985386832 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79882.C0, PEqualNP.Outside.L_meta_79882.ok0, by decide, by decide, by decide +kernel⟩
