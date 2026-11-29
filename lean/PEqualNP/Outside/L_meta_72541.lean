import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72541

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [11, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72541

theorem PEqualNP.Outside.L_meta_72541 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495521 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72541.C0, PEqualNP.Outside.L_meta_72541.ok0, by decide, by decide, by decide +kernel⟩
