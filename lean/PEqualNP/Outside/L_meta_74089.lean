import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74089

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.or, [15, 17]⟩], 18⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_74089

theorem PEqualNP.Outside.L_meta_74089 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983457 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74089.C0, PEqualNP.Outside.L_meta_74089.ok0, by decide, by decide, by decide +kernel⟩
